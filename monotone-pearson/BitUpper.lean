import BitCover
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


open Pulses
variable {a s g : Nat}

theorem ceiling (x : Seq) (n : Nat) (wp : 0<W) :
    ∃ t, ∀ k, k≤n → varAt W x k≤4*level W t := by
  obtain ⟨u,h⟩ : ∃ u : Nat, ∀ k, k≤n → varAt W x k≤u := by
    induction n with
    | zero => exact ⟨(varAt W x 0).toNat, fun k hk => by rw [show k=0 by omega]; omega⟩
    | succ n ih =>
      obtain ⟨v,w⟩ := ih
      refine ⟨v+(varAt W x (n+1)).toNat,?_⟩
      intro k hk
      by_cases b : k=n+1
      · subst k; omega
      have := w k (by omega)
      omega
  have pos : (u:Int)<(2:Int)^u := by
    have t : (u:Int)<((2^u:Nat):Int) := by have := Nat.lt_two_pow_self (n:=u); omega
    rwa [Int.natCast_pow,show ((2:Nat):Int)=2 by decide] at t
  have r := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤W by omega)
    (show 0≤(2:Int)^u by omega)
  rw [Int.one_mul] at r
  have t := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤2^u by omega)
    (show 0≤(W:Int)*2^u by omega)
  rw [Int.mul_one] at t
  exact ⟨u,fun k hk => by have := h k hk; unfold level; omega⟩

theorem shortBound (wp : 0<W) (yp : 0<cov W y y) (parts : Parts y W s)
    (short : n+n≤W) (cap : ∀ j, j<n+W → mag (x j)≤2^a)
    (gap : ∀ i, i≤n → MarginZero x y W ((g:Int)*g) i) :
    switches n (accepted x y W 0 1)≤(a+2)*(5632*s*(g*g)) := by
  obtain ⟨t,u⟩ := ceiling x n wp
  let mark := charged W x y g
  let f (i) := hits (mark i) n
  let C (i) := Classical.choose (crop x y g i short cap)
  let v : Levels W (t+1) s a g y f :=
    ⟨fun i => (C i).z,fun i => (C i).m,fun i => (C i).s,wp,yp,parts,
     fun i _ => (C i).short,fun i _ => (C i).lo,fun i _ => (C i).hi,
     fun i _ => (C i).amp,fun i _ => (C i).paid,fun i _ => (C i).eq⟩
  apply Nat.le_trans _ v.bound
  apply countCover mark
  intro k h e
  obtain ⟨j,hj,r⟩ := switchPay wp yp (gap k (by omega)) (gap _ h) e
    (show max (varAt W x k) (varAt W x (k+1))≤4*level W t by
      have := u k (by omega); have := u (k+1) h; omega)
  exact ⟨j,by omega,chargedIff.mpr r⟩

theorem shiftedSwitches (x y : Seq) (W l m : Nat) :
    switches (l+m) (accepted x y W 0 1)=switches l (accepted x y W 0 1)+
      switches m (accepted (shift x l) y W 0 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,switches,ih,switches.eq_2 _ m,Nat.add_assoc]
    simp only [accepted,energy,atShift,Nat.add_assoc]

/-- Actual zero-threshold output count with no text piece budget or
energy-ratio hypothesis. The template needs no amplitude bound. -/
theorem outputsBounded (wp : 0<W) (yp : 0<cov W y y) (parts : Parts y W s)
    (len : n≤W) (cap : ∀ j, j<n+W → mag (x j)≤2^a)
    (gap : ∀ i, i≤n → MarginZero x y W ((g:Int)*g) i) :
    outputs x y W n 0 1≤(a+2)*(5632*s*(g*g))+1 := by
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
    have r := shortBound (x:=x) (n:=l) wp yp parts (by unfold l; omega)
      (a:=a) (fun i h => cap i (by omega)) (fun i h => gap _ (by omega))
    have t := shortBound (x:=shift x (l+1)) (n:=m) wp yp parts (by unfold m l; omega)
      (a:=a) (fun i h => cap (l+1+i) (by omega)) (g:=g) (by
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
#print axioms outputsBounded


/-- Reduction of all zero-threshold switches on a short span to a
single window of at most a+b+1 dyadic levels. The two variation budgets
are stated explicitly, so the reduction does not require a fixed type
of piecewise encoding. -/
theorem localizeSwitches {r b : Nat} (wp : 0<W) (yp : 0<cov W y y)
    (short : n+n≤W) (cap : ∀ j, j<n+W → mag (x j)≤2^a)
    (gap : ∀ i, i≤n → MarginZero x y W ((g:Int)*g) i)
    (text : mass (n+W-1) (forward x)≤4*r*2^a)
    (temp : tv W y≤(W:Int)*(8*s*2^b)) :
    let K := switches n (accepted x y W 0 1)
    K*K≤720896*r*s*(g*g) ∨ ∃ i j, j≤a+b+1 ∧
      K≤2*VariationBudget.total (fun k => hits (charged W x y g (i+k)) n) j := by
  intro K
  obtain ⟨t,u⟩ := ceiling x n wp
  let mark := charged W x y g
  let f (i) := hits (mark i) n
  let C (i) := Classical.choose (crop x y g i short cap)
  let v : Slices W (t+1) r s a b g y f :=
    ⟨fun i => (C i).z,fun i => (C i).m,fun i => (C i).s,wp,yp,temp,
     fun i _ => (C i).short,fun i _ => (C i).lo,fun i _ => (C i).hi,
     fun i _ => Int.le_trans (Classical.choose_spec (crop x y g i short cap)) text,
     fun i _ => (C i).paid,fun i _ => (C i).eq⟩
  have low : K≤VariationBudget.total f (t+1) := by
    apply countCover mark
    intro k h e
    obtain ⟨j,hj,r⟩ := switchPay wp yp (gap k (by omega)) (gap _ h) e
      (show max (varAt W x k) (varAt W x (k+1))≤4*level W t by
        have := u k (by omega); have := u (k+1) h; omega)
    exact ⟨j,by omega,chargedIff.mpr r⟩
  rcases v.localize with b|⟨i,j,_,w,z⟩
  · exact .inl (Nat.le_trans (Nat.mul_le_mul low low) b)
  exact .inr ⟨i,j,w,Nat.le_trans low z⟩

#print axioms localizeSwitches

end PatternBound.Bounded
