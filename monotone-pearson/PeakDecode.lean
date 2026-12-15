import PeakPack
namespace TripleSearch

namespace Trains.Pack
open Ledger Coherent BlockError CorrelationKernel

def packed (b : Int) (p : Nat) : List Tile → Int
  | [] => 0
  | v::vs => (v.count:Int)*(high b v.span v.sign*low b p v.span v.wave+
      high b v.span v.wave*low b p v.span v.sign)+packed b p vs

theorem linear (b : Int) (p : Nat) (a : Int) (x y z : Seq) :
    low b p (p+1) (fun i => a*(x i+y i)+z i) =
    a*(low b p (p+1) x+low b p (p+1) y)+low b p (p+1) z := by
  unfold low
  rw [←Carrier.add (p+1) (fun i => x i*b^(p-i)),
      ←PatternBound.left,←Carrier.add]
  apply congrSum;intro d _
  rw [Int.add_mul,Int.mul_assoc,Int.add_mul]

theorem packedMod (b : Int) (p : Nat) (vs : List Tile)
    (ok : vs.all (admissible (p+1))=true) :
    b^p ∣ packed b p vs - low b p (p+1) (traceScore vs) := by
  induction vs with
  | nil =>
    simp only [packed,show traceScore []=(fun _ => 0) by rfl,low,
      Int.zero_mul,Carrier.flat,Int.sub_zero];exact ⟨0,by simp⟩
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have ap := ok.1
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ap
    have x := product b p v.span v.sign v.wave ap.1.2.2
    have y := product b p v.span v.wave v.sign ap.1.2.2
    have e := Int.dvd_add (Int.dvd_trans (Int.dvd_add x y) (Int.dvd_mul_left (v.count:Int) _)) (ih ok.2)
    rw [packed,show traceScore (v::vs)=(fun i =>
      (v.count:Int)*(slide v.span i v.sign v.wave+slide v.span i v.wave v.sign)+traceScore vs i)
        by funext i; rfl,linear]
    simp only [Int.mul_add,Int.mul_sub] at e ⊢
    obtain ⟨w,hw⟩ := e
    exact ⟨w,by omega⟩

/-- Lower powers encode successively larger positive offsets. -/
theorem decode (b : Int) (p : Nat) (x : Seq) (pos : 0<b)
    (small : ∀ i, (x i).natAbs<b.natAbs)
    (test : b^p ∣ low b p (p+1) x) : ∀ j, 0<j → j≤p → x j=0 := by
  induction p with
  | zero => intros; omega
  | succ p ih =>
    have step : low b (p+1) (p+1+1) x = b*low b p (p+1) x+x (p+1) := by
      unfold low
      rw [total.eq_2 _ (p+1),Nat.sub_self,Int.pow_zero,Int.mul_one,
        ←PatternBound.left]
      congr 1
      apply congrSum;intro i hi
      rw [show p+1-i=p-i+1 by omega,Int.pow_succ]
      ac_rfl
    rw [step,Int.pow_succ,Int.mul_comm (b^p)] at test
    have m := Int.dvd_trans (Int.dvd_mul_right b (b^p)) test
    have bit : x (p+1)=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (by obtain ⟨w,hw⟩ := Int.dvd_sub m (Int.dvd_mul_right b (low b p (p+1) x)); exact ⟨w,by omega⟩) (small _)
    rw [bit,Int.add_zero] at test
    have rest := (Int.mul_dvd_mul_iff_left (by omega : b≠0)).mp test
    intro j hj hi
    by_cases h : j=p+1
    · rwa [h]
    exact ih rest _ hj (by omega)

#print axioms linear
#print axioms packedMod
#print axioms decode
end Trains.Pack
end TripleSearch
