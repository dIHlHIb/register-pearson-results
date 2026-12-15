import SharpGlue
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- A finite, all-length inequality. No piece budget on the binary text. -/
theorem upper {y : Seq} {n k : Nat} (parts : Ledger.AP y n k)
    (x : Seq) (bin : binary x) (h t : Nat) (hp : 0<h) :
    let F := product x y n (t+h)-product x y n t
    (9*((h:Int)*h)-1)*(F*F)≤(k:Int)*(16*h*h*h*total n (sq y)) := by
  obtain ⟨qp,p⟩ := positive h (by omega)
  change denom h*(gap x y n h t*gap x y n h t)≤(k:Int)*(numerator h*total n (sq y))
  induction parts generalizing x with
  | nil => simp [gap,product,total]
  | @atom y n a s eq =>
    rw [Int.natCast_one,Int.one_mul]
    exact piece a s _ _ bin n h t hp eq
  | @join y n m k l _ _ left right =>
    have eq : gap x y (n+m) h t=gap x y n h t+gap (shift x n) (shift y n) m h t := by
      rw [gap,splitProduct,splitProduct,gap,gap];omega
    rw [eq,Int.natCast_add,splitSum,Int.mul_add (numerator h)]
    exact glue _ _ _ _ _ _ _ qp (by omega) (by omega)
      (Int.mul_nonneg (Int.le_of_lt p) (energyPos _ y))
      (Int.mul_nonneg (Int.le_of_lt p) (energyPos _ (shift y n)))
      (left x bin) (right (shift x n) (fun i => bin _))

#print axioms upper
end TripleSearch.Lag
