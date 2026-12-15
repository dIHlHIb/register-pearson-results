import EntropyCharge
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem crossPrice (n d C R s x : Int) (np : 0≤n) (sp : 0≤s) (rp : 0≤R)
    (h : 2*(d*(C-d))≤R*R) (sqb : x*x≤n*(d*(C-d))*(2*(n*(s*s)))) :
    x≤R*(n*s) := by
  apply squareBound (Int.mul_nonneg rp (Int.mul_nonneg np sp))
  apply Int.le_trans sqb
  have e := Int.mul_le_mul_of_nonneg_right h (RampEnergy.sqn (n*s))
  rw [show 2*(d*(C-d))*(n*s*(n*s))=n*(d*(C-d))*(2*(n*(s*s))) by ac_rfl,
    show R*R*(n*s*(n*s))=R*(n*s)*(R*(n*s)) by ac_rfl] at e
  exact e

theorem centerCross (p z : Seq) (n : Nat) (s d : Int) (avg : total n p=n*d) :
    inner (fun i => 2*d+p i) z n =
      3*d*total n z+inner (centered p d) (centered z s) n := by
  have e : inner (fun i => 2*d+p i) z n=
      total n (fun i => 3*d*z i+centered p d i*centered z s i+centered p d i*s) := by
    apply congrSum;intro i _
    simp only [centered,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc];omega
  have t : total n (centered p d)=0 := by
    unfold centered
    rw [Carrier.sub,avg,Carrier.flat,Int.sub_self]
  rw [e,Carrier.add,Carrier.add,Carrier.factor,t,Int.zero_mul,Int.add_zero,
      PatternBound.left]
  rfl

theorem momentBudget (p z : Seq) (n : Nat) (s d C R : Int)
    (bounds : ∀ i, i<n → 0≤p i ∧ p i≤C)
    (avg : total n p=n*d) (mom : energy z n=n*s)
    (four : energy (sq z) n≤3*(n*(s*s))) (sp : 0≤s) (rp : 0≤R)
    (h : 2*(d*(C-d))≤R*R) :
    inner (fun i => 2*d+p i) (sq z) n≤(3*d+R)*(n*s) := by
  have a := variance p n d C avg bounds
  have b : energy (centered (sq z) s) n≤2*(n*(s*s)) := by
    rw [varId _ n s mom];omega
  have ap : 0≤(n:Int)*(d*(C-d)) := Int.le_trans (energyPos _ _) a
  have v := Int.mul_le_mul a b (energyPos _ _) ap
  have q := crossPrice n d C R s _ (by omega) sp rp h
    (Int.le_trans (cs (centered p d) (centered (sq z) s) n) v)
  rw [centerCross p _ _ s d avg,Int.add_mul]
  unfold energy at mom
  rw [mom]
  exact Int.add_le_add (Int.le_refl _) q

#print axioms crossPrice
#print axioms centerCross
#print axioms momentBudget
end TripleSearch.Universal
