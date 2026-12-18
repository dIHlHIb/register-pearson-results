import ScaleTrim
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {J m n k : Nat} {w y : Seq} {S : Scales J}

def remainder (S : Scales J) (w y z : Seq) (n : Nat) :=
  Universal.inner (mixed S w) y n-Universal.inner w z n

theorem trim (b : Bounds S w) (p : AP y n k) :
    ∃ z : Seq, Cover S.cutoff z n k ∧ Universal.energy z n≤multiplier S*Universal.energy y n ∧
      remainder S w y z n*remainder S w y z n≤
        (k:Int)*err S*Universal.energy y n := by
  induction p generalizing w with
  | nil =>
    exact ⟨zero,.nil _,by simp [Universal.energy,total],
      by simp [remainder,Universal.inner,total]⟩
  | @atom y n u d p =>
    have a : Aff y n := ⟨u,d,p⟩
    obtain ⟨l,t⟩ := keepPiece S a
    refine ⟨_,l,t,?_⟩
    simpa [remainder] using trimError b a
  | @join y n m k l _ _ i j =>
    obtain ⟨u,a,q,r⟩ := i b
    obtain ⟨v,t,z,e⟩ := j (boundsTail b n)
    have c : Universal.energy (cat n u v) n=Universal.energy u n := by
      apply congrSum;intro i l;simp [sq,cat,l]
    have f : Universal.inner w (cat n u v) n=Universal.inner w u n := by
      apply congrSum;intro i l;simp [cat,l]
    refine ⟨cat n u v,a.cat t,?_,?_⟩
    · rw [full,full y,c,shiftCat,Int.mul_add];omega
    have h : remainder S w y (cat n u v) (n+m)=
        remainder S w y u n+remainder S (shift w n) (shift y n) v m := by
      unfold remainder
      rw [Universal.expand,Universal.expand w,shiftCat,f,mixShift];omega
    rw [h,full,Int.natCast_add,Int.add_mul _ _ (err S)]
    have L := Int.mul_nonneg (show (0:Int)≤k by omega) (errPos S)
    have R := Int.mul_nonneg (show (0:Int)≤l by omega) (errPos S)
    simpa only [Int.one_mul] using Lag.glue 1 _ _ _ _ _ _ (by decide) L R (energyPos _ _) (energyPos _ _)
      (by rw [Int.one_mul];exact r) (by rw [Int.one_mul];exact e)

/-- Split a long arbitrary affine template test into a bounded-filter
    estimate and a scale-averaging error. The estimates are homogeneous. -/
theorem reduction {T : Nat} {A : Int} (localBound : Budget w (T*S.cutoff) A)
    (a : 0≤A) (pos : 0<T) (b : Bounds S w) (p : AP y n k) :
    ∃ u v : Int, Universal.inner (mixed S w) y n=u+v ∧
      (T:Int)*(u*u)≤A*(fee T k:Int)*(multiplier S*Universal.energy y n) ∧
      v*v≤(k:Int)*err S*Universal.energy y n := by
  obtain ⟨z,h,e,r⟩ := trim b p
  exact ⟨_,_,show Universal.inner (mixed S w) y n=Universal.inner w z n+
          remainder S w y z n by unfold remainder;omega,
    Int.le_trans (chunks localBound a pos h)
      (Int.mul_le_mul_of_nonneg_left e (Int.mul_nonneg a (by omega))),r⟩


#print axioms reduction
end TripleSearch.Frame
