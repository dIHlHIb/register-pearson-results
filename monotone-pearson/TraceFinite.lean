import TraceSynthesis
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw

theorem nonzeroDot (x y : Seq) (W i : Nat) (nz : product x y W i≠0) :
    0<W ∧ 0<total W (sq y) := by
  induction W with
  | zero => exact (nz rfl).elim
  | succ W ih =>
    refine ⟨by omega,?_⟩
    rw [total,sq]
    by_cases h : y W=0
    · have t : product x y W i≠0 := by
        intro e
        apply nz
        rw [product,total,h,Int.zero_mul,Int.add_zero]
        exact e
      rw [h,Int.zero_mul,Int.add_zero]
      exact (ih t).2
    have u := PatternBound.energyPos W y
    have z := RampEnergy.sqn (y W)
    have v := Int.mul_ne_zero h h
    omega

/-- A sufficient, entirely finite hypothesis on the requested integer samples.
The construction subtracts the first requested sample. -/
theorem finiteTrace (p : Seq) (n D J j : Nat) (w : Nat → Nat) (fit : n≤4^J)
    (diff : ∃ i, i≤n ∧ p i≠p 0)
    (mod : ∀ t, t≤J → ∀ a b, a≤n → b≤n → a≤b+4^t → b≤a+4^t →
      -(w t:Int)≤p b-p a ∧ p b-p a≤w t)
    (room : ∀ i, i≤J → 2*(4*w i)<2^D)
    (live : 0<w J) (size : (J+1)*D≤2^j) :
    ∃ (x y : Seq) (W k : Nat), 0<W ∧ 0<total W (sq y) ∧ binary x ∧ AP y W k ∧ total W y=0 ∧ k≤12*2^j ∧
      (k:Int)*total W (sq y)≤((24*(2*2^j*2^J*seminorm w J)*(2*2^j*2^J*seminorm w J):Nat):Int) ∧
      ∀ i, i≤n → 4*cov W (shift x i) (shift x i)=(W:Int)*W ∧
        cov W (shift x i) y=(W:Int)*(2^j*(2*(4^J*(p i-p 0)))) := by
  let q : Curve := fun t => p (clamp n t)-p 0
  have m (t : Nat) (ht : t<J) : Modulus (4^t) q (w t) := by
    apply extend n _ (fun i => p i-p 0)
    intro a b ha hb l r
    have := mod t (by omega) a b ha hb l r
    omega
  have top (t : Int) : -(w J:Int)≤q t ∧ q t≤w J :=
    mod J (by omega) 0 (clamp n t) (by omega) (by unfold clamp;omega) (by omega)
      (by unfold clamp;omega)
  have u : 0<charge w J := by
    have a : (0:Nat)<2^J := Nat.pow_pos (by decide)
    have := Nat.mul_pos a (show 0<2*w J by omega)
    unfold charge;omega
  obtain ⟨x,y,W,k,b,a,z,l,e,v⟩ := sufficient q n D J j w m room top u size
  obtain ⟨r,hr,ne⟩ := diff
  have nz : product x y W r≠0 := by
    rw [(v r hr).2.1]
    have h : q r≠0 := by
      unfold q clamp
      rw [show min n (r:Int).toNat=r by omega];omega
    have g : 0<(4:Int)^J := Int.pow_pos (by decide)
    exact Int.mul_ne_zero (Int.ne_of_gt (dyPos _))
      (Int.mul_ne_zero (by decide) (Int.mul_ne_zero (Int.ne_of_gt g) h))
  have ⟨pos,pow⟩ := nonzeroDot x y W r nz
  refine ⟨x,y,W,k,pos,pow,b,a,z,l,e,?_⟩
  intro i hi
  have h : q i=p i-p 0 := by
    unfold q clamp
    rw [show min n (i:Int).toNat=i by omega]
  rw [←h]
  exact ⟨(v i hi).1,(v i hi).2.2⟩

#print axioms nonzeroDot
#print axioms finiteTrace
end TripleSearch.Trace
