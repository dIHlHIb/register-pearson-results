import CoherentGap
namespace Coherent
open BlockError CorrelationKernel Pulses MarginRaw MarginRows

theorem positions {j P : Nat} (pos : 0<P) (f : Seq)
    (nz : train P P f j≠0) : ∃ k : Nat, j+1=(k+1)*P := by
  by_cases h : P-1≤j ∧ (j-(P-1))%P=0
  · have e := Nat.div_add_mod (j-(P-1)) P
    rw [h.2,Nat.add_zero] at e
    refine ⟨(j-(P-1))/P,?_⟩
    rw [Nat.succ_mul,Nat.mul_comm _ P]; omega
  exact False.elim (nz (by simp [train,h]))

theorem spacedSupport {P S : Nat} (r q b : Nat) (pos : 0<P) (fit : b≤r) :
    ∃ indexes : List Nat, indexes.length=r+(q+r) ∧
      ∀ j, j<S+q*P+(r*P-1) → spaced S P q b j≠0 → j∈indexes := by
  let front := (List.range r).map (fun i => (i+1)*P-1)
  let back := (List.range (q+r)).map (fun i => S+((i+1)*P-1))
  refine ⟨front++back,by simp [front,back],?_⟩
  intro j hj nz
  unfold spaced signal at nz
  split at nz
  · obtain ⟨k,t⟩ := positions pos _ nz
    rw [Nat.succ_mul] at t
    have small : k+1<b := by
      unfold train at nz
      split at nz
      · rw [show j-(P-1)=k*P by omega,Nat.mul_div_cancel _ pos,shield] at nz
        split at nz
        · assumption
        contradiction
      contradiction
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),by
      rw [Nat.succ_mul]; omega⟩)
  obtain ⟨k,t⟩ := positions pos _ nz
  have bound : k<q+r := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_right P bad
    rw [Nat.add_mul] at this
    rw [Nat.succ_mul] at t
    omega
  exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr bound,by omega⟩)

theorem waveSupport (W z : Nat) :
    ∃ indexes : List Nat, indexes.length=z ∧ ∀ i, i<W → wave W z i≠0 → i∈indexes := by
  refine ⟨(List.range z).map (fun i => W-z+i),by simp,?_⟩
  intro i hi ne
  have start : W-z≤i := Nat.le_of_not_gt (fun bad => ne (by rw [wave,if_neg (by omega)]))
  exact List.mem_map.mpr ⟨i-(W-z),List.mem_range.mpr (by omega),by omega⟩

theorem attainAt {r m b q g S : Nat} (mp : 0<m) (qp : 0<q)
    (qfit : q≤b) (fit : b≤r) (pay : b*m≤q*(g*g)) (room : r*(2*m)≤S) :
    let P := 2*m
    let W := S+q*P
    let x := spaced S P q b
    let y := wave W (q*P)
    Segments x (W+(r*P-1)) (2*(r+q+r)) ∧ Segments y W (2*(q*P)) ∧
    outputs x y W (r*P-1) 0 1=r*m ∧
    ∀ i, i<r*P →
      let v := cov W (shift x i) (shift x i)
      let z := (W:Int)*((b:Int)*sq (A b) (i/P))
      MarginZero x y W (24*((g:Int)*g)) i ∧ z≤8*v ∧ v≤3*z ∧
        (i/P<b → v=(W:Int)*(q+b-1)-(q+b-1:Int)*(q+b-1)) := by
  let P := 2*m
  let W := S+q*P
  have pos : 0<P := by unfold P; omega
  obtain ⟨u,ul,um⟩ := spacedSupport (S:=S) r q b pos fit
  obtain ⟨v,vl,vm⟩ := waveSupport W (q*P)
  have text := pulseCuts _ _ u um
  have pat := pulseCuts _ _ v vm
  rw [ul,←Nat.add_assoc] at text
  rw [vl] at pat
  exact ⟨text,pat,count rfl pos qp qfit (by omega),
    fun i hi => ⟨gap rfl pos qp qfit fit hi room pay,(norm rfl pos qp qfit fit hi room).2⟩⟩

/-- Joint witness. r and m control the number of hits, q the number of
    pulses observed at once, b the number at each amplitude, g the gap. -/
theorem attain {r m b q g : Nat} (mp : 0<m) (qp : 0<q)
    (qfit : q≤b) (fit : b≤r) (pay : b*m≤q*(g*g)) :
    let P := 2*m
    let W := r*P+q*P
    let x := input r P q b
    let y := wave W (q*P)
    Segments x (W+(r*P-1)) (2*(r+q+r)) ∧ Segments y W (2*(q*P)) ∧
    outputs x y W (r*P-1) 0 1=r*m ∧
    ∀ i, i<r*P →
      let v := cov W (shift x i) (shift x i)
      let z := (W:Int)*((b:Int)*sq (A b) (i/P))
      MarginZero x y W (24*((g:Int)*g)) i ∧ z≤8*v ∧ v≤3*z ∧
        (i/P<b → v=(W:Int)*(q+b-1)-(q+b-1:Int)*(q+b-1)) := by
  exact attainAt mp qp qfit fit pay (Nat.le_refl _)

#print axioms spacedSupport
#print axioms attainAt
#print axioms attain
end Coherent
