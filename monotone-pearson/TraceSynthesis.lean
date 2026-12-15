import TracePack
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw

theorem binaryCov (x : Seq) (bin : binary x) (n : Nat) (half : 2*total n x=(n:Int)) :
    4*cov n x x=(n:Int)*n := by
  have t : total n (fun i => x i*x i)=total n x := by
    apply congrSum
    intro i _
    rcases bin i with h|h <;> simp [h]
  rw [cov,t,←half]
  simp only [show (2:Int)=1+1 by decide,show (4:Int)=1+1+1+1 by decide,Int.add_mul,
    Int.mul_add,Int.one_mul];omega

theorem budgetCost (k E R T B : Nat) (pieces : k≤12*R)
    (power : E≤2*R*(2*T*B)*(2*T*B)) :
    k*E≤24*(2*R*T*B)*(2*R*T*B) := by
  apply Nat.le_trans (Nat.mul_le_mul pieces power)
  apply Nat.le_of_eq
  rw [show (24:Nat)=12*2 by decide]
  ac_rfl

/-- An explicit integer realization. W denotes the window length.
The covariance here includes the extra factor W throughout. -/
theorem sufficient (p : Curve) (n D J j : Nat) (w : Nat → Nat)
    (mod : ∀ i, i<J → Modulus (4^i) p (w i))
    (room : ∀ i, i≤J → 2*(4*w i)<2^D)
    (top : ∀ i, -(w J:Int)≤p i ∧ p i≤w J)
    (live : 0<charge w J) (size : (J+1)*D≤2^j) :
    ∃ (x y : Seq) (W k : Nat), binary x ∧ AP y W k ∧ total W y=0 ∧ k≤12*2^j ∧
      (k:Int)*total W (sq y)≤((24*(2*2^j*2^J*seminorm w J)*(2*2^j*2^J*seminorm w J):Nat):Int) ∧
      ∀ i, i≤n → 4*cov W (shift x i) (shift x i)=(W:Int)*W ∧
        product x y W i=2^j*(2*(4^J*p i)) ∧
        cov W (shift x i) y=(W:Int)*(2^j*(2*(4^J*p i))) := by
  let cs := plan p w D J
  let ls := pack (debt cs) j cs
  obtain ⟨s,b,t,u⟩ := exactPlan p w D J mod room top
  obtain ⟨a,g,h,d⟩ := efficiency cs j s (by rw [b]; exact size) (by rw [t];exact live)
  let W := width n ls
  let x := loop W (assemble n Lane.text ls)
  let y := assemble n Lane.wave ls
  obtain ⟨bin,ap,z,e,v⟩ := synthesis n ls a
  have k : 4*ls.length≤12*2^j := by unfold ls;omega
  refine ⟨x,y,W,4*ls.length,bin,ap,z,k,?_,?_⟩
  · have pos := PatternBound.energyPos W y
    change 0≤total (width n ls) (sq (assemble n Lane.wave ls)) at pos
    rw [e] at pos ⊢
    have cap : watts ls≤((2*2^j*(2*2^J*seminorm w J)*(2*2^J*seminorm w J):Nat):Int) := by
      rw [←price,←t]
      exact h
    have bnd := budgetCost _ (watts ls).toNat _ (2^J) (seminorm w J) k (by omega)
    have q := Int.ofNat_le.mpr bnd
    rw [Int.natCast_mul,Int.toNat_of_nonneg pos] at q
    exact q
  · intro i hi
    obtain ⟨bal,c⟩ := v i hi
    refine ⟨binaryCov _ (fun m => bin _) _ bal,?_⟩
    refine ⟨?_,by rw [c,d,u]⟩
    have ix : ∀ k, k<W → x k=assemble n Lane.text ls k := by
      intro k hk
      unfold x loop;rw [Nat.mod_eq_of_lt hk]
    rw [assembledValue n i hi ls x ix,d,u]

#print axioms binaryCov
#print axioms budgetCost
#print axioms sufficient
end TripleSearch.Trace
