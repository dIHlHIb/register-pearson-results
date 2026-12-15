import UniversalHigh
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

variable {w : Seq} {h m : Nat} {P R : Int}

theorem massBound (localE : ∀ s, energy (shift w s) m≤P)
    (rp : 0≤R) (price : (h:Int)*P≤R*R) (fit : h≤m)
    (s n : Nat) (short : n≤h) : mag (total n (shift w s))≤R := by
  apply squareBound rp
  rw [Lag.sqmag]
  have e : energy (shift w s) n≤P := by
    have t := localE s
    have b := full (shift w s) n (m-n)
    rw [Nat.add_sub_of_le (show n≤m by omega)] at b
    have : 0≤energy (shift (shift w s) n) (m-n) := energyPos _ _
    omega
  exact Int.le_trans (cauchy n (shift w s)) (Int.le_trans
    (Int.mul_le_mul (show (n:Int)≤h by omega) e (energyPos _ _) (by omega)) price)

theorem gapMass (small : ∀ s n, n≤h → mag (total n (shift w s))≤R)
    (s t n : Nat) (left : s≤t+h) (right : t≤s+h) :
    mag (total n (shift w s)-total n (shift w t))≤2*R := by
  have u (i j : Nat) (near : i≤j) (d : j≤i+h) :
      mag (total n (shift w i)-total n (shift w j))≤2*R := by
    have a := splitSum n (j-i) (shift w i)
    have b := splitSum (j-i) n (shift w i)
    change _ = _ + total (j-i) (shift (shift w i) n) at a
    change _ = _ + total n (shift (shift w i) (j-i)) at b
    rw [move] at a
    rw [Nat.add_comm (j-i) n,move,Nat.add_sub_of_le near] at b
    have l := small i (j-i) (by omega)
    have r := small (i+n) (j-i) (by omega)
    unfold mag at l r ⊢
    split at l <;> split at r <;> split <;> omega
  by_cases st : s≤t
  · exact u s t st right
  have a := u t s (by omega) left
  unfold mag at a ⊢
  split at a <;> split <;> omega

theorem highSum (small : ∀ s n, n≤h → mag (total n (shift w s))≤R)
    (i n : Nat) :
    mag (total n (shift (high w h) i))≤(h:Int)*(h*(2*R)) := by
  let F := fun a j t => w (i+a+h)-w (i+a+(h-j+t))
  have eq : total n (shift (high w h) i) =
      total n (fun a => total h (fun j => total h (F a j))) := by
    apply congrSum;intro a _; exact differences w h (i+a)
  rw [eq,swap n h]
  apply boundMag;intro j hj
  rw [swap n h]
  apply boundMag;intro t ht
  unfold F
  rw [Carrier.sub]
  have e (k : Nat) : (fun a => w (i+a+k))=shift w (i+k) := by
    funext a;unfold shift;congr 1;omega
  rw [e,e]
  exact gapMass small _ _ n (by omega) (by omega)

#print axioms massBound
#print axioms gapMass
#print axioms highSum
end TripleSearch.Universal
