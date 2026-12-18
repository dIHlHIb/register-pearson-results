import BankLayout
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {xs : List Slot} {S n : Nat}
theorem balance (xs : List Slot) (S : Nat) :
    2*total (size S xs) (samples S (xs.map Prod.fst))=(size S xs:Int) := by
  induction xs with
  | nil => simp [size,total]
  | cons a xs ih =>
    rw [size,List.map_cons,samples,totalCat,page,totalCat]
    unfold Trace.flip
    simp only [Carrier.sub,Carrier.flat,Int.mul_one,Int.natCast_add]
    omega

theorem textBits {bs : List Seq} (S : Nat) (h : ∀ b∈bs, binary b) :
    binary (samples S bs) := by
  induction bs with
  | nil => exact fun _ => .inl rfl
  | cons b t ih =>
    have p := h b (by simp)
    intro i;rw [samples];unfold cat
    split
    · unfold page cat Trace.flip
      split
      · exact p i
      rcases p (i-S) with e|e <;> omega
    exact ih (fun _ r => h _ (by simp [r])) _

theorem programPower (h : ∀ a∈xs, room S n a) :
    total (size S xs) (program S xs)=0 ∧
      Universal.energy (program S xs) (size S xs)=power xs := by
  unfold Universal.energy
  induction xs with
  | nil => simp [size,total,power]
  | cons v xs ih =>
    obtain ⟨p,q⟩ := ih (fun _ r => h _ (by simp [r]))
    obtain ⟨b,_|a⟩ := v
    · rw [size,program,pad,sqCat,totalCat,totalCat,p,q,power]
      have z : total (S+S) zero=0 := zeros _ _ (by intros;rfl)
      have y : total (S+S) (sq zero)=0 := zeros _ _ (by intros;rfl)
      rw [z,y,Int.zero_add,Int.zero_add];exact ⟨rfl,rfl⟩
    have l := h (b,some a) (by simp)
    change a.size+n≤S at l
    obtain ⟨r,s⟩ := laws (S:=S) (a:=a) (by omega)
    unfold Universal.energy at s
    rw [size,program,sqCat,totalCat,totalCat,p,q,power,s,r,Int.zero_add]
    exact ⟨rfl,rfl⟩


#print axioms balance
#print axioms programPower
end TripleSearch.Frame
