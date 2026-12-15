import TraceAllot
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

def pack (U j : Nat) : List Channel → List Lane
  | [] => []
  | c::cs => row U j c ++ pack U j cs

theorem twoLists (bs ds : List Lane) :
    watts (bs++ds)=watts bs+watts ds ∧
    ∀ i, answer (bs++ds) i=answer bs i+answer ds i := by
  have sum (a b : List Int) : (a++b).sum=a.sum+b.sum := by
    induction a with
    | nil => simp
    | cons x a ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]
  simp [watts,answer,sum]

theorem packed (cs : List Channel) (j U : Nat) (good : safe cs) (room : debt cs≤U) :
    let ls := pack U j cs
    (∀ l ∈ ls, binary l.b) ∧ ls.length*U≤cs.length*U+2*(2^j*debt cs) ∧
    watts ls≤((2*2^j*U*debt cs:Nat):Int) ∧
    ∀ i, answer ls i=(2:Int)^j*predict cs i := by
  induction cs with
  | nil => simp [debt,pack,watts,answer,predict]
  | cons c cs ih =>
    have sum : debt (c::cs)=c.w+debt cs := by simp [debt]
    rw [sum] at room
    obtain ⟨a,b,d,e⟩ := rowCost U j c (by omega) (good c (by simp))
    obtain ⟨f,g,h,k⟩ := ih (fun y hy => good y (by simp [hy])) (by omega)
    obtain ⟨z,v⟩ := twoLists (row U j c) (pack U j cs)
    rw [pack]
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact a x hx
      exact f x hx
    · rw [List.length_append,List.length_cons,sum,Nat.add_mul,Nat.add_mul,
        Nat.one_mul,Nat.mul_add (2^j)]
      omega
    · rw [z,sum,Nat.mul_add,Int.natCast_add]
      exact Int.add_le_add d h
    · intro i
      rw [v,e,k,show predict (c::cs) i=c.read i+predict cs i by simp [predict],Int.mul_add]

theorem efficiency (cs : List Channel) (j : Nat) (good : safe cs)
    (budget : cs.length≤2^j) (live : 0<debt cs) :
    let ls := pack (debt cs) j cs
    (∀ l ∈ ls, binary l.b) ∧ ls.length≤3*2^j ∧
    watts ls≤((2*2^j*debt cs*debt cs:Nat):Int) ∧
    ∀ i, answer ls i=(2:Int)^j*predict cs i := by
  obtain ⟨a,b,c,d⟩ := packed cs j (debt cs) good (by omega)
  refine ⟨a,?_,c,d⟩
  apply Nat.le_of_mul_le_mul_right _ live
  rw [Nat.mul_assoc]
  have := Nat.mul_le_mul_right (debt cs) budget
  omega

#print axioms packed
#print axioms efficiency
end TripleSearch.Trace
