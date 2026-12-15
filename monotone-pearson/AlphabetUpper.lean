import AlphabetSplit
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


variable {s g m : Nat}

theorem groupCharge {f : Nat → Nat} {P : Nat} {tag : Nat → Nat}
    (range : ∀ i, i<n → f i≠0 → tag i<m)
    (ineq : ∀ i j, i<n → j<n → f i≠0 → f j≠0 → tag i=tag j → 2^j*f i≤2^i*P) :
    VariationBudget.total f n≤m*(2*P) := by
  let part (b i) := if tag i=b then f i else 0
  have bound (b l) (len : l≤n) : VariationBudget.total (part b) l≤2*P := by
    induction l with
    | zero => simp [VariationBudget.total]
    | succ l ih =>
      by_cases z : part b l=0
      · rw [VariationBudget.total,z,Nat.add_zero]; exact ih (by omega)
      have t : tag l=b := by unfold part at z; split at z <;> omega
      have u : f l≠0 := by simpa [part,t] using z
      have high := Nat.le_of_mul_le_mul_left (ineq l l len len u u rfl)
        (show 0<2^l from Nat.pow_pos (by decide))
      have low : VariationBudget.total (part b) l*1≤P := by
        apply ScaleWindow.leftSeries
        intro i hi
        by_cases c : f i=0
        · simp [part,c]
        by_cases a : tag i=b
        · rw [show part b i=f i by simp [part,a],Nat.mul_one]
          apply Nat.le_of_mul_le_mul_left _ (show 0<2^i from Nat.pow_pos (by decide))
          rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)]
          exact ineq _ _ (by omega) len c u (by omega)
        simp [part,a]
      rw [VariationBudget.total,show part b l=f l by simp [part,t]]
      omega
  suffices VariationBudget.total f n≤VariationBudget.total
      (fun b => VariationBudget.total (part b) n) m by
    refine Nat.le_trans this ?_
    clear range this
    induction m with
    | zero => simp [VariationBudget.total]
    | succ m ih =>
      rw [VariationBudget.total,Nat.succ_mul]; exact Nat.add_le_add ih (bound _ _ (by omega))
  have sum (j l) : VariationBudget.total (fun b => VariationBudget.total (part b) (l+1)) j=
      VariationBudget.total (fun b => VariationBudget.total (part b) l) j+
      VariationBudget.total (fun b => part b l) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [VariationBudget.total,ih,VariationBudget.total.eq_2 (part j),
        VariationBudget.total.eq_2 (fun b => VariationBudget.total (part b) l),
        VariationBudget.total.eq_2 (fun b => part b l)]; omega
  clear ineq bound
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [VariationBudget.total,sum]
    refine Nat.add_le_add (ih (fun i h => range i (by omega))) ?_
    by_cases c : f n=0
    · omega
    have w := range n (by omega) c
    clear range ih
    induction m with
    | zero => omega
    | succ m ih =>
      rw [VariationBudget.total]
      by_cases b : tag n=m
      · simp [part,b]
      have := ih (by omega); omega


theorem letterPair {C R M A B : Int} (rp : 0<R) (cp : 0≤C)
    (cap : C*C≤R*R*M) (high : R*2^j≤C*B)
    (low : R*(n:Int)*A≤C*(208*2^i)) (pair : B≤2*A) :
    (2:Int)^j*n≤2^i*(416*M) := by
  have t := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans high (Int.mul_le_mul_of_nonneg_left pair cp)) (Int.mul_nonneg (Int.le_of_lt rp)
      (show 0≤(n:Int) by omega))
  have v := Int.mul_le_mul_of_nonneg_left low (Int.mul_nonneg (show (0:Int)≤2 by decide) cp)
  have q := Int.mul_le_mul_of_nonneg_right cap
    (show 0≤416*(2:Int)^i from Int.le_of_lt (Int.mul_pos (by decide) (Int.pow_pos (by decide))))
  have aux (x y : Int) (e : x=y) : x≤y := by omega
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos rp rp)
  rw [show (416:Int)=2*208 by decide] at q ⊢
  exact Int.le_trans (aux _ _ (by ac_rfl)) (Int.le_trans t (Int.le_trans (aux _ _ (by ac_rfl))
    (Int.le_trans v (Int.le_trans (aux _ _ (by ac_rfl)) (Int.le_trans q (aux _ _ (by ac_rfl)))))))

def Bands (x : Seq) (c : Int) (n m : Nat) :=
  ∃ tag : Nat → Nat, ∀ i, i<n → x i≠c → tag i<m ∧
    ∀ j, j<n → x j≠c → tag i=tag j → mag (x j-c)≤2*mag (x i-c)

theorem bandCharges (wp : 0<W) (yp : 0<cov W y y) (parts : Parts y W s)
    (short : n+n≤W) (u : Anchor W n x c) (bands : Bands x c (n+W) m)
    (g t : Nat) :
    VariationBudget.total (fun i => hits (charged W x y g i) n) t≤m*(851968*s*(g*g)) := by
  obtain ⟨R,rp,lo,hi⟩ := root (Int.mul_pos (show 0<(W:Int) by omega) yp)
  obtain ⟨tag,h⟩ := bands
  let C := 4*(g:Int)*tv W y
  let f := fun i => hits (charged W x y g i) n
  have a (i) : ∃ j, f i≠0 → j<n+W ∧ x j≠c ∧ R*2^i≤C*mag (x j-c) ∧
      R*(f i:Int)*mag (x j-c)≤C*(208*2^i) := by
    by_cases v : f i=0
    · exact ⟨0,fun t => False.elim (t v)⟩
    obtain ⟨j,l,p,q⟩ := atLetter wp short u rp lo v
    refine ⟨j,fun _ => ⟨l,?_,p,q⟩⟩
    intro b
    rw [b,Int.sub_self,show mag 0=0 by decide,Int.mul_zero] at p
    have := Int.mul_pos rp (show 0<(2:Int)^i from Int.pow_pos (by decide)); omega
  let pos := fun i => Classical.choose (a i)
  have spec (i) := Classical.choose_spec (a i)
  have cp : 0≤C := Int.mul_nonneg (by omega) (nonneg _ _ (fun _ _ => nn _))
  have cc : C*C≤R*R*(1024*s*((g:Int)*g)) := by
    have r := Int.le_trans (parts.bound wp) (Int.mul_le_mul_of_nonneg_left hi (by omega))
    have w := Int.mul_le_mul_of_nonneg_left r
      (Int.mul_nonneg (show (0:Int)≤16 by decide) (RampEnergy.sqn (g:Int)))
    have aux (x y : Int) (e : x=y) : x≤y := by omega
    unfold C
    rw [show (1024:Int)=16*16*4 by decide]
    rw [show (16:Int)=4*4 by decide] at w ⊢
    exact Int.le_trans (aux _ _ (by ac_rfl)) (Int.le_trans w (aux _ _ (by ac_rfl)))
  rw [show 851968=2*(416*1024) by decide,
      show 2*(416*1024)*s*(g*g)=2*(416*(1024*s*(g*g))) by ac_rfl]
  apply groupCharge (tag:=fun i => tag (pos i))
  · intro i _ z
    exact (h _ ((spec i) z).1 ((spec i) z).2.1).1
  intro i j _ _ b d e
  obtain ⟨l,r,_,p⟩ := spec i b
  obtain ⟨w,yq,v,_⟩ := spec j d
  have z := letterPair rp cp cc v p ((h _ l r).2 _ w yq e)
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by decide,
    show ((416:Nat):Int)=416 by decide,show ((1024:Nat):Int)=1024 by decide]
  exact z
#print axioms bandCharges


open Pulses
theorem byBands (wp : 0<W) (yp : 0<cov W y y) (parts : Parts y W s)
    (short : n+n≤W) (u : Anchor W n x c) (bands : Bands x c (n+W) m)
    (gap : ∀ i, i≤n → MarginZero x y W ((g:Int)*g) i) :
    switches n (accepted x y W 0 1)≤m*(851968*s*(g*g)) := by
  obtain ⟨t,v⟩ := ceiling x n wp
  apply Nat.le_trans _ (bandCharges wp yp parts short u bands g (t+1))
  apply countCover (charged W x y g)
  intro k h e
  obtain ⟨j,hj,r⟩ := switchPay wp yp (gap k (by omega)) (gap _ h) e
    (show max (varAt W x k) (varAt W x (k+1))≤4*level W t by
      have := v k (by omega); have := v (k+1) h; omega)
  exact ⟨j,by omega,chargedIff.mpr r⟩

def Alphabet (x : Seq) (n m : Nat) :=
  ∃ tag : Nat → Nat, ∀ i, i<n → tag i<m ∧ ∀ j, j<n → tag i=tag j → x i=x j

theorem Alphabet.prefix (u : Alphabet x n m) (le : i≤n) : Alphabet x i m := by
  obtain ⟨t,h⟩ := u
  exact ⟨t,fun j hj => ⟨(h _ (by omega)).1,fun k hk => (h _ (by omega)).2 k (by omega)⟩⟩

theorem Alphabet.part (u : Alphabet x n m) (le : i+j≤n) : Alphabet (shift x i) j m := by
  obtain ⟨t,h⟩ := u
  exact ⟨fun k => t (i+k),fun k hk => ⟨(h (i+k) (by omega)).1,
    fun v hv => (h (i+k) (by omega)).2 (i+v) (by omega)⟩⟩

theorem byAlphabet (wp : 0<W) (yp : 0<cov W y y) (parts : Parts y W s)
    (short : n+n≤W) (alph : Alphabet x (n+W) m)
    (gap : ∀ i, i≤n → MarginZero x y W ((g:Int)*g) i) :
    switches n (accepted x y W 0 1)≤m*(851968*s*(g*g)) := by
  obtain ⟨j,_,u⟩ := anchor x wp short
  apply byBands wp yp parts short u _ gap
  obtain ⟨t,h⟩ := alph
  refine ⟨t,fun i hi _ => ⟨(h i hi).1,?_⟩⟩
  intro k hk _ eq
  rw [(h i hi).2 k hk eq]
  have := nn (x k-x j)
  omega

/-- Only the number of text letters matters. There is no input
amplitude cap and no hypothesis on the spread of window norms. -/
theorem outputsByAlphabet (wp : 0<W) (yp : 0<cov W y y) (parts : Parts y W s)
    (len : n≤W) (alph : Alphabet x (n+W) m)
    (gap : ∀ i, i≤n → MarginZero x y W ((g:Int)*g) i) :
    outputs x y W n 0 1≤m*(851968*s*(g*g))+1 := by
  cases n with
  | zero =>
    have r := runCount 0 (accepted x y W 0 1)
    unfold outputs
    simp only [switches] at r
    split at r <;> omega
  | succ n =>
    let l := (n+1)/2
    let m := n-l
    have e : n+1=l+1+m := by unfold m l; omega
    have r := byAlphabet (x:=x) (n:=l) wp yp parts (by unfold l; omega)
      (alph.prefix (by omega)) (fun i h => gap _ (by omega))
    have t := byAlphabet (x:=shift x (l+1)) (n:=m) wp yp parts (by unfold m l; omega)
      (alph.part (i:=l+1) (by omega)) (g:=g) (by
        intro i hi
        unfold MarginZero energy
        rw [atShift]
        exact gap _ (by omega))
    have b := runCount (n+1) (accepted x y W 0 1)
    rw [e,shiftedSwitches,switches.eq_2] at b
    unfold outputs
    rw [e]
    unfold jump at b
    split at b <;> split at b <;> split at b <;> omega
#print axioms outputsByAlphabet
#print axioms byBands
end PatternBound.Bounded
