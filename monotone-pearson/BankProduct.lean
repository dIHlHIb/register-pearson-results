import BankPower
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {xs : List Slot} {S n i : Nat} {x : Seq}

theorem readProgram (h : ∀ a∈xs, room S n a) (hi : i≤n)
    (fits : ∀ j, j<size S xs → x j=samples S (xs.map Prod.fst) j) :
    product x (program S xs) (size S xs) i=output xs i := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih =>
    have r (j : Nat) (l : j<size S xs) :
        shift x (S+S) j=samples S (xs.map Prod.fst) j := by
      rw [shift,fits _ (by rw [size];omega),List.map_cons,samples]
      exact congrFun (shiftCat _ _ _) j
    have good := ih (fun _ m => h _ (by simp [m])) r
    obtain ⟨b,_|a⟩ := v
    · have z : product x (program S ((b,none)::xs)) (S+S) i=0 := by
        apply zeros
        intro j l;simp [program,pad,cat,l,zero]
      rw [size,splitProduct,z,program,pad,shiftCat,good,output,Int.zero_add]
    have p := h (b,some a) (by simp)
    change a.size+n≤S at p
    have eq : product x (program S ((b,some a)::xs)) (S+S) i=
        product x (pair S a) (S+S) i := by
      apply congrSum;intro j l;simp [program,cat,l]
    rw [size,splitProduct,eq,program,shiftCat,good,output]
    have d (j : Nat) (l : j<S+S) : x j=page S b j := by
      rw [fits _ (by rw [size];omega),List.map_cons,samples];simp [cat,l]
    rw [answerPage (a:=a) (i:=i) (by omega) d]


#print axioms readProgram
end TripleSearch.Frame
