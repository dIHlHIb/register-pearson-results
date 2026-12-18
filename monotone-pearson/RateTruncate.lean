import ScaleTheorem
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {x y : Seq} {A P : Int} {n k L T : Nat}

def uniformSum (x : Seq) (A : Int) := ∀ i j, mag (total j (shift x i))≤A
theorem uniformSum.tail (p : uniformSum x A) (n : Nat) : uniformSum (shift x n) A := by
  intro i j;rw [move];exact p _ _

theorem truncateAP (b : uniformSum x A) (a : 0≤A)
    (w : 48*(A*A)≤(L:Int)*P) (q : 0≤P) (p : AP y n k) :
    ∃ z : Seq, Cover L z n k ∧ Universal.energy z n≤Universal.energy y n ∧
      (Universal.inner x y n-Universal.inner x z n)*(Universal.inner x y n-Universal.inner x z n)≤
      (k:Int)*P*Universal.energy y n := by
  induction p generalizing x with
  | nil => exact ⟨y,.nil _,Int.le_refl _,by simp [Universal.inner,total]⟩
  | @atom y m u d h =>
    by_cases l : m≤L
    · exact ⟨y,Cover.singleton (.inl ⟨l,.atom _ _ h⟩),Int.le_refl _,
        by simpa using Int.mul_nonneg q (energyPos m y)⟩
    refine ⟨zero,Cover.singleton (.inr (by intros;rfl)),?_,?_⟩
    · have z : Universal.energy zero m=0 := by
        apply zeros;intro i t;simp [sq,zero]
      rw [z];exact energyPos _ _
    have z : Universal.inner x zero m=0 := by apply zeros;intro i _;simp [zero]
    rw [z,Int.sub_zero,Int.natCast_one,Int.one_mul]
    cases m with
    | zero => omega
    | succ m =>
      exact Universal.tailPrice x y m _ _ _ _ a h (fun i => by simpa [start] using b 0 i)
        (Int.le_trans w (Int.mul_le_mul_of_nonneg_right (by omega) q))
  | @join y n m k j _ _ ih ir =>
    obtain ⟨f,l,c,t⟩ := ih b
    obtain ⟨g,h,r,v⟩ := ir (b.tail n)
    have d : Universal.energy (cat n f g) n=Universal.energy f n := by
      apply congrSum;intro i u;simp [cat,sq,u]
    have e : Universal.inner x (cat n f g) n=Universal.inner x f n := by
      apply congrSum;intro i u;simp [cat,u]
    refine ⟨cat n f g,l.cat h,?_,?_⟩
    · rw [full,full y,d,shiftCat];omega
    rw [Universal.expand,Universal.expand x,shiftCat,e,full,Int.natCast_add,Int.add_mul,
      show ∀ a b c d:Int,a+b-(c+d)=a-c+(b-d) by intros;omega]
    simpa only [Int.one_mul] using Lag.glue 1 _ _ _ _ _ _ (by decide)
      (Int.mul_nonneg (show (0:Int)≤k by omega) q)
      (Int.mul_nonneg (show (0:Int)≤j by omega) q) (energyPos _ _) (energyPos _ _)
      (by rw [Int.one_mul];exact t) (by rw [Int.one_mul];exact v)

#print axioms truncateAP
end TripleSearch.Frame
