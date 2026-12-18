import BankProduct
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


theorem lengthFormula (S : Nat) (xs : List Slot) :
    size S xs=(S+S)*xs.length := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih => rw [size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- The common text is chosen before all template programs.
    Only active copies and their interstitial gaps contribute pieces.
    All covariance numerators include the factor W. -/
theorem commonText (S n : Nat) (bs : List Seq) (bin : ∀ b∈bs, binary b) :
    let W := (S+S)*bs.length
    ∃ x : Seq, binary x ∧ (∀ i, 4*cov W (shift x i) (shift x i)=(W:Int)*W) ∧
      ∀ xs : List Slot, xs.map Prod.fst=bs → (∀ a∈xs, room S n a) →
        ∃ y : Seq, AP y W (1+spent xs) ∧ total W y=0 ∧
          Universal.energy y W=power xs ∧ cov W y y=(W:Int)*power xs ∧
          ∀ i, i≤n → cov W (shift x i) y=(W:Int)*output xs i := by
  intro W
  let x := loop W (samples S bs)
  have bx : binary x := fun _ => textBits S bin _
  have half : 2*total W (samples S bs)=(W:Int) := by
    have p := balance (bs.map (fun b => (b,none))) S
    simpa [lengthFormula,W,List.map_map,Function.comp_def] using p
  refine ⟨x,bx,?_,?_⟩
  · intro i
    apply binaryCov _ (fun j => bx (i+j))
    change 2*total W (shift x i)=(W:Int)
    unfold x
    rwa [cyclic]
  intro xs u h
  have eq : W=size S xs := by unfold W;rw [←u,List.length_map,lengthFormula]
  obtain ⟨p,q⟩ := programPower h
  have e := padProgram h 0
  rw [Nat.zero_add,show pad 0 (program S xs)=program S xs by funext i;simp [pad,cat]] at e
  rw [eq]
  refine ⟨program S xs,e,p,q,?_,?_⟩
  · rw [cov,p,Int.mul_zero,Int.sub_zero,←q]
    rfl
  intro i hi
  have g := readProgram (x:=x) h hi (by
    intro j l;unfold x loop;rw [Nat.mod_eq_of_lt (by omega),u])
  rw [cov,p,Int.mul_zero,Int.sub_zero,←g];congr 1
  apply congrSum;intro j _;exact Int.mul_comm _ _


#print axioms commonText
end TripleSearch.Frame
