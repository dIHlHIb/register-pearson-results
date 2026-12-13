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

theorem cuts {r P : Nat} (q b : Nat) (pos : 0<P) :
    Segments (input r P q b) (r*P+q*P+(r*P-1)) (2*(r+q+r)) := by
  let indexes := (List.range (r+q+r)).map (fun k => (k+1)*P-1)
  have bound : ∀ j, j<r*P+q*P+(r*P-1) → input r P q b j≠0 → j∈indexes := by
    intro j hj nz
    have ex : ∃ k : Nat, j+1=(k+1)*P := by
      unfold input signal at nz
      split at nz
      · exact positions pos _ nz
      · obtain ⟨k,eq⟩ := positions pos _ nz
        refine ⟨r+k,?_⟩
        rw [Nat.add_assoc,Nat.add_mul]
        omega
    obtain ⟨k,eq⟩ := ex
    have lt : k<r+q+r := by
      apply Nat.lt_of_not_ge
      intro wrong
      have u := Nat.mul_le_mul_right P wrong
      rw [Nat.add_mul,Nat.add_mul] at u
      rw [Nat.succ_mul] at eq
      omega
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr lt,by omega⟩
  simpa [indexes] using pulseCuts _ _ indexes bound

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
  let P := 2*m
  let W := r*P+q*P
  have pos : 0<P := by unfold P; omega
  have pat := pulseCuts (wave W (q*P)) W
    ((List.range (q*P)).map (fun i => W-q*P+i)) (by
      intro i hi ne
      have start : W-q*P≤i := by
        exact Nat.le_of_not_gt (fun bad => ne (by rw [wave,if_neg (by omega)]))
      exact List.mem_map.mpr ⟨i-(W-q*P),List.mem_range.mpr (by omega),by omega⟩)
  simp only [List.length_map,List.length_range] at pat
  exact ⟨cuts q b pos,pat,count rfl pos qp qfit (by omega),
    fun i hi => ⟨gap rfl pos qp qfit fit hi pay,(norm rfl pos qp qfit fit hi).2⟩⟩
#print axioms cuts
#print axioms attain
end Coherent
