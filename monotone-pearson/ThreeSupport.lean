import ThreePolar
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def champions : List Quadratic := [
  ⟨101376,0,0⟩,
  ⟨58608,31680,39600⟩,
  ⟨13860,41580,124740⟩,
  ⟨0,0,221760⟩]

def remaining : List Quadratic := [
  ⟨101376,0,0⟩,
  ⟨74844,2772,36036⟩,
  ⟨74844,0,41580⟩,
  ⟨73194,5082,32802⟩,
  ⟨71082,6930,30690⟩,
  ⟨69762,5082,47586⟩,
  ⟨69762,2310,53130⟩,
  ⟨68937,8415,29205⟩,
  ⟨68112,7392,44352⟩,
  ⟨66913,9625,28105⟩,
  ⟨66000,9240,42240⟩,
  ⟨65058,10626,27258⟩,
  ⟨64680,0,64680⟩,
  ⟨63855,10725,40755⟩,
  ⟨63690,29370,28050⟩,
  ⟨62370,29106,29106⟩,
  ⟨61831,11935,39655⟩,
  ⟨59976,12936,38808⟩,
  ⟨58608,31680,39600⟩,
  ⟨57288,31416,40656⟩,
  ⟨53130,30030,42042⟩,
  ⟨51282,6930,90090⟩,
  ⟨46200,9240,101640⟩,
  ⟨43890,25410,43890⟩,
  ⟨42042,25410,53130⟩,
  ⟨40128,22440,76560⟩,
  ⟨38808,22176,77616⟩,
  ⟨36960,27720,64680⟩,
  ⟨36498,30030,53130⟩,
  ⟨34650,20790,79002⟩,
  ⟨27720,0,138600⟩,
  ⟨25410,16170,80850⟩,
  ⟨25344,38016,57024⟩,
  ⟨24948,41580,69300⟩,
  ⟨22176,44352,88704⟩,
  ⟨18480,18480,101640⟩,
  ⟨18018,20790,90090⟩,
  ⟨13860,41580,124740⟩,
  ⟨0,0,221760⟩]


def chart (b : Bool) (z : Quadratic) := if b then z.swap else z

def control (p : Quadratic) (b : Bool) : Bool :=
  (List.range 8).all (fun i => champions.any (fun q => covers (chart b p) (chart b q) i))

theorem subInterval (x y : Int) (lo : 0≤y) (m : Nat)
    (h : 8*y≤((m:Int)+1)*x) :
    ∃ i : Nat, i≤m ∧ (i:Int)*x≤8*y ∧ 8*y≤((i:Int)+1)*x := by
  induction m with
  | zero =>
    refine ⟨0,by omega,?_,h⟩
    rw [Int.natCast_zero,Int.zero_mul];omega
  | succ m ih =>
    rw [Int.natCast_succ] at h
    by_cases t : 8*y≤((m:Int)+1)*x
    · obtain ⟨i,g,a,b⟩ := ih t
      exact ⟨i,by omega,a,b⟩
    exact ⟨m+1,by omega,by rw [Int.natCast_succ];omega,by rw [Int.natCast_succ];exact h⟩

theorem sector (p : Quadratic) (b : Bool) (x y : Int) (lo : 0≤y) (hi : y≤x)
    (ok : control p b=true) :
    ∃ q ∈ champions, (chart b p).test x y≤(chart b q).test x y := by
  obtain ⟨i,v,l,r⟩ := subInterval x y lo 7 (by rw [show ((7:Nat):Int)+1=8 by decide];omega)
  obtain ⟨q,qh,g⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok i
    (List.mem_range.mpr (by omega)))
  exact ⟨q,qh,interval _ _ _ _ _ g l r⟩

theorem reversal (p : Quadratic) (x y : Int) :
    (chart true p).test y x=p.test x y := by
  simp only [chart,if_pos,Quadratic.swap,Quadratic.test,Int.mul_comm y x];omega

theorem upperFrom (p : Quadratic) (x y : Int) (hx : 0≤x) (hy : 0≤y)
    (ok : control p false && control p true) :
    ∃ q ∈ champions, p.test x y≤q.test x y := by
  have ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
  rcases Int.le_total x y with e|e
  · obtain ⟨q,v,u⟩ := sector p true y x hx e r
    rw [reversal,reversal] at u
    exact ⟨_,v,u⟩
  exact sector p false x y hy e l

#print axioms subInterval
#print axioms sector
#print axioms upperFrom
end TripleSearch.Lag
