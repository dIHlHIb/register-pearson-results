import SeparatePower
import CarrierCertificate
namespace Separate
open Coherent CorrelationKernel MarginRaw BlockError Pulses
variable {r s W H G S a b h g m q : Nat}

open Carrier

private theorem cut {u n k : Nat} {x : Seq} (h : ∃ c : List Nat,
    c.length=u ∧ ∀ j, j<n → x j≠0 → j∈c) (len : 2*u≤k) : Pieces x n k := by
  obtain ⟨c,t,f⟩ := h
  refine ⟨c++c.map (·+1),by simp; omega,?_⟩
  intro i lo hi ne
  by_cases v : x i=0
  · have p := f (i-1) (by omega) (by omega)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,p,by omega⟩)
  exact List.mem_append_left _ (f i hi v)

private theorem relax {x y : Seq} {i : Nat} (pr : 5*g≤G)
    (t : MarginZero x y W (24*((g:Int)*g)) i) : MarginZero x y W ((G:Int)*G) i := by
  have l : 5*(g:Int)≤G := by omega
  have z := Int.mul_le_mul l l (by omega) (by omega)
  rw [show 5*(g:Int)*(5*g)=25*((g:Int)*g) by
    rw [show (25:Int)=5*5 by decide]; ac_rfl] at z
  have := RampEnergy.sqn g
  exact ⟨t.1,Int.le_trans t.2 (Int.mul_le_mul_of_nonneg_right (by omega) (RampEnergy.sqn _))⟩

theorem powerMono {j k : Nat} (e : j≤k) : (2:Int)^j≤2^k := by
  induction k with
  | zero => rw [show j=0 by omega]; exact Int.le_refl _
  | succ k ih =>
    by_cases t : j=k+1
    · rw [t]; exact Int.le_refl _
    have := ih (by omega)
    have v : 0<(2:Int)^k := Int.pow_pos (by decide)
    rw [Int.pow_succ]; omega

theorem Choice.amplitude {d P i : Nat} (w : Choice r s W H G S h g a b m q)
    (hp : 0<H) (pp : 0<P) (n : W=d+q*P) (hi : i<W+(a*P-1)) :
    0≤spaced d P q b i ∧ spaced d P q b i≤(2:Int)^(H-1) ∧
      (spaced d P q b i=0 ∨ ∃ t, t<H ∧ spaced d P q b i=(2:Int)^t) := by
  have z : 0<(2:Int)^(H-1) := Int.pow_pos (by decide)
  have bp := Nat.lt_of_lt_of_le w.tests w.small
  have := w.active
  have aP := Nat.mul_pos w.active pp
  unfold spaced signal
  split
  · unfold train shield
    have o : ∃ t, t<H ∧ (1:Int)=2^t := ⟨0,hp,by decide⟩
    (repeat' split) <;> first | omega | exact ⟨by decide,z,Or.inr o⟩
  rename_i le
  unfold train
  split
  · rename_i cond
    let j := (i-d-(P-1))/P
    have lt : j+1<q+a := by
      have u : j<q+a-1 := by
        apply (Nat.div_lt_iff_lt_mul pp).mpr
        rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul]
        omega
      omega
    have l : (j+1-q)/b<h := (Nat.div_lt_iff_lt_mul bp).mpr (by
      have := w.spread; omega)
    have := w.levels
    exact ⟨Int.le_of_lt (Int.pow_pos (by decide)),powerMono (by change (j+1-q)/b≤_; omega),
      Or.inr ⟨(j+1-q)/b,by omega,rfl⟩⟩
  omega

/-- Independent budgets for text and template. Both input signals are
piecewise constant. The lengths, cuts, energy ratio, gap and actual number
of output intervals are certified simultaneously. -/
theorem lowerBounded (hr : 8≤r) (hs : 9≤s) (width : 4≤W) (st : 1≤H) (pg : 5≤G) :
    ∃ (x y : Seq) (n : Nat), n≤W ∧ (∀ i, i<W+n → 0≤x i ∧ x i≤(2:Int)^(H-1) ∧
      (x i=0 ∨ ∃ t, t<H ∧ x i=(2:Int)^t)) ∧
      (∀ i, -1≤y i ∧ y i≤1) ∧ Pieces x (W+n) (r-1) ∧ Pieces y W (s-1) ∧
      (∀ i, i≤n → MarginZero x y W ((G:Int)*G) i) ∧
      (∀ i j, i≤n → j≤n → cov W (shift x i) (shift x i)≤
        4^(H-1)*cov W (shift x j) (shift x j)) ∧
      Reaches r s W H G (outputs x y W n 0 1) 10000 := by
  obtain ⟨S,h,g,a,b,m,q,w⟩ := parameters hr hs width st pg
  let P := 2*m
  have pp : 0<P := Nat.mul_pos (by decide) w.pos
  have ap := Nat.mul_pos w.active pp
  have room : a*P+q*P≤W := by
    have z := Nat.mul_le_mul_right P (Nat.le_trans w.small w.fit)
    have eq : 4*a*m=2*(a*P) := by
      unfold P
      rw [show 4=2*2 by decide]; ac_rfl
    have := w.space
    omega
  let d := W-q*P
  have full : W=d+q*P := by unfold d; omega
  have far : a*P≤d := by unfold d; omega
  let x := spaced d P q b
  let y := wave W (q*P)
  have pack := attainAt w.pos w.tests w.small w.fit w.paid far
  dsimp only at pack
  obtain ⟨_,_,ans,gap⟩ := pack
  have v (i) (hi : i≤a*P-1) := gap i (show i<a*P by omega)
  have eq : outputs x y W (a*P-1) 0 1=a*m := by unfold y; rw [full]; exact ans
  refine ⟨x,y,a*P-1,by omega,(fun _ h => w.amplitude st pp full h),(by
    intro i; unfold y wave; (repeat' split) <;> omega),?_,?_,?_,?_,by rw [eq]; exact w.reaches⟩
  · rw [full]
    apply cut (spacedSupport a q b pp w.fit)
    have := w.text
    have := w.small
    have := w.fit
    omega
  · apply cut (waveSupport W (q*P))
    have := w.template
    rw [show q*P=2*(q*m) by unfold P; ac_rfl]; omega
  · intro i hi
    unfold y
    rw [full]
    exact relax w.precision (v i hi).1
  intro i j hi hj
  rw [full]
  have u := (v i hi).2
  have t := (v j hj).2
  have fi : i/P<a := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
  have fj : j/P<a := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
  have pos := (norm (r:=a) (i:=j) rfl pp w.tests w.small w.fit (show j<a*P by omega) far).1
  apply w.ratio (i/P) (j/P) fi
  · exact Int.le_of_lt pos
  · intro z
    exact (u.2.2 (show i/P<b by omega)).trans (t.2.2 (show j/P<b by omega)).symm
  · rw [full]; exact u.2.1
  · rw [full]; exact t.1

theorem lower (hr : 8≤r) (hs : 9≤s) (width : 4≤W) (st : 1≤H) (pg : 5≤G) :
    ∃ (x y : Seq) (n : Nat), n≤W ∧ Pieces x (W+n) (r-1) ∧ Pieces y W (s-1) ∧
      (∀ i, i≤n → MarginZero x y W ((G:Int)*G) i) ∧
      (∀ i j, i≤n → j≤n → cov W (shift x i) (shift x i)≤
        4^(H-1)*cov W (shift x j) (shift x j)) ∧
      Reaches r s W H G (outputs x y W n 0 1) 10000 := by
  obtain ⟨x,y,n,t,_,_,u,v,w,b,c⟩ := lowerBounded hr hs width st pg
  exact ⟨x,y,n,t,u,v,w,b,c⟩

#print axioms lowerBounded
#print axioms lower

end Separate
