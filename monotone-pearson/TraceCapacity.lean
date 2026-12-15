import TraceColumns
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw

theorem circular (cs : List Col) (n : Nat) (pos : 0<cs.length)
    (good : ∀ b ∈ cs, binary b.2) (ref : signedSum cs 0=0) :
    ∃ x : Seq, binary x ∧ ∀ i, i<n →
      x (i+cs.length*n)=x i ∧
      2*diff (product x (blocks n (levels cs 0)) (cs.length*n)) i=signedSum cs (i+1) := by
  cases cs with
  | nil => simp at pos
  | cons c cs =>
    let x := traceBits n (bit c) (c::cs)
    refine ⟨x,bitText _ _ _ (by intro i;unfold bit;split <;> simp),?_⟩
    intro i hi
    constructor
    · rw [Nat.add_comm]
      change shift x ((c::cs).length*n) i=x i
      unfold x
      rw [slice]
      simp [traceBits,cat,hi]
    · have u := readout (c::cs) 0 n i (bit c) hi good
      rw [←count (c::cs) 0,stepList]
      simp only [signs _ good,ref,loss,Int.neg_zero,Int.sub_zero,Int.zero_mul,Int.mul_zero,
        Int.add_zero] at u
      exact u

theorem integrate (x y p : Seq) (W n : Nat)
    (localStep : ∀ i, i<n → x (i+W)=x i ∧ diff (product x y W) i=diff p i) :
    ∀ i, i≤n → total W (shift x i)=total W x ∧
      product x y W i-product x y W 0=p i-p 0 := by
  intro i hi
  induction i with
  | zero =>
    have t : shift x 0=x := by funext i; simp [shift]
    rw [t];omega
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨t,v⟩ := localStep i (by omega)
    have u := PatternBound.slide W i x
    unfold diff at v
    omega

/-- Exactly D disjoint constant pieces suffice if 2^D exceeds twice
the largest absolute requested increment. -/
theorem capacity (p : Seq) (A D n : Nat) (pos : 0<D) (room : 2*A<2^D)
    (inc : ∀ i, i<n → -(A:Int)≤diff p i ∧ diff p i≤A) :
    ∃ (x : Seq) (as : List Int), binary x ∧ as.length=D ∧
      AP (blocks n as) (D*n) D ∧
      ∀ i, i≤n → total (D*n) (shift x i)=total (D*n) x ∧
        product x (blocks n as) (D*n) i-product x (blocks n as) (D*n) 0=p i-p 0 := by
  let q : Nat → Nat := fun
    | 0 => A
    | i+1 => if i<n then (diff p i+A).toNat else A
  have ok (i : Nat) : q i≤2*A := by
    cases i with
    | zero => change A≤2*A;omega
    | succ i =>
      dsimp only [q]
      split
      · have := inc i (by omega);omega
      omega
  let cs := digits (2*A) q D
  obtain ⟨l,_,g,t⟩ := expand _ q _ ok room
  have z : signedSum cs 0=0 := by
    rw [t];change 2*(A:Int)-↑(2*A:Nat)=0;omega
  obtain ⟨x,b,v⟩ := circular cs n (by rw [l];omega) g z
  refine ⟨x,levels cs 0,b,(count cs 0).trans l,?_,?_⟩
  · have a := blockAP n (levels cs 0)
    rw [count,l] at a;exact a
  apply integrate
  intro i hi
  have h := v i hi
  rw [l,t] at h
  have u : q (i+1)=(diff p i+A).toNat := if_pos hi
  rw [u] at h
  have := inc i hi
  exact ⟨h.1,by omega⟩

#print axioms circular
#print axioms integrate
#print axioms capacity
end TripleSearch.Trace
