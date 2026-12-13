import PulseWindows
namespace Pulses
open BlockError CorrelationKernel MarginRaw
variable {W L m i u : Nat}

private theorem slide (x : Seq) (n i : Nat) :
    total n (shift x (i+1))+x i=total n (shift x i)+x (i+n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total]
    rw [show shift x (i+1) n=x (i+(n+1)) by unfold shift; congr 1; omega,
      show shift x i n=x (i+n) by rfl]
    omega

theorem mass (f : Seq) (pos : 0<L) (fit : i<W) :
    total W (shift (train W L f) i)=total (i/L+1) f := by
  induction i with
  | zero =>
    simp only [Nat.zero_div]
    have wp : W-1<W := by omega
    rw [totalAt W (W-1) wp]
    · simp [shift,train,total]
    intro j hj ne
    simp [shift,train,show ¬W-1≤j by omega]
  | succ i ih =>
    have advance := slide (train W L f) W i
    rw [ih (by omega)] at advance
    have z : train W L f i=0 := by simp [train,show ¬W-1≤i by omega]
    rw [z,Int.add_zero,train,show i+W-(W-1)=i+1 by omega] at advance
    have rem := Nat.mod_lt (i+1) pos
    have q := Nat.div_add_mod (i+1) L
    by_cases multiple : (i+1)%L=0
    · have eq : (i+1)/L=i/L+1 := by
        have a := Nat.div_add_mod i L
        have b := Nat.mod_lt i pos
        apply Nat.eq_of_mul_eq_mul_left pos
        rw [Nat.mul_succ]
        have hi := Nat.mul_le_mul_left L (show (i+1)/L≤i/L+1 by
          exact Nat.le_of_not_gt (fun gt => by
            have := Nat.mul_le_mul_left L gt
            rw [Nat.mul_succ,Nat.mul_succ] at this
            omega))
        have lo := Nat.mul_le_mul_left L (show i/L+1≤(i+1)/L by
          have lt : i/L<(i+1)/L := by
            apply Nat.lt_of_not_ge
            intro wrong
            have := Nat.mul_le_mul_left L wrong
            omega
          exact lt)
        rw [Nat.mul_succ] at hi lo
        omega
      rw [if_pos ⟨by omega,multiple⟩,←eq] at advance
      rw [advance]; exact (total.eq_2 _ _).symm
    · have eq : (i+1)/L=i/L := by
        have a := Nat.div_add_mod i L
        have b := Nat.mod_lt i pos
        apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro gt <;>
          have t := Nat.mul_le_mul_left L gt <;> rw [Nat.mul_succ] at t <;> omega
      rw [if_neg (by simp [multiple]),Int.add_zero] at advance
      rw [advance,eq]

theorem moments (f : Seq) (pos : 0<L) (fit : i<W) :
    cov W (shift (train W L f) i) (shift (train W L f) i) =
      (W:Int)*total (i/L+1) (fun j => f j*f j) -
      total (i/L+1) f*total (i/L+1) f := by
  have sq : (fun j => shift (train W L f) i j*shift (train W L f) i j) =
      shift (train W L (fun j => f j*f j)) i := by
    funext j
    simp only [shift,train]
    split <;> simp
  rw [cov,sq,mass _ pos fit,mass _ pos fit]

theorem pulseCuts (x : Seq) (N : Nat) (xs : List Nat)
    (mem : ∀ j, j<N → x j≠0 → j∈xs) :
    MarginRows.Segments x N (2*xs.length) := by
  refine ⟨xs++xs.map (·+1),by simp; omega,?_⟩
  intro j lo hi ne
  by_cases a : x j≠0
  · left; exact List.mem_append.mpr (Or.inl (mem j hi a))
  by_cases b : x (j-1)≠0
  · right; exact List.mem_append.mpr (Or.inl (mem _ (by omega) b))
  by_cases c : x (j-2)≠0
  · right
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨_,mem _ (by omega) c,show j-2+1=j-1 by omega⟩))
  apply False.elim
  apply ne
  have eq := d2_zero_of_equal_step x (j-2) (by
    rw [show j-2+2=j by omega,show j-2+1=j-1 by omega]; omega)
  rwa [Nat.sub_add_cancel lo] at eq

theorem sparse (f : Seq) (pos : 0<L) (fit : L≤W) (len : W=u*L) :
    MarginRows.Segments (train W L f) (W-1+W) (2*u) ∧
    MarginRows.Segments (wave W L) W (2*L) := by
  constructor
  · have h := pulseCuts (train W L f) (W-1+W)
      ((List.range u).map (fun k => W-1+L*k)) (by
        intro j hj ne
        by_cases hit : W-1≤j ∧ (j-(W-1))%L=0
        · have b : (j-(W-1))/L<u := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
          have e := Nat.div_add_mod (j-(W-1)) L
          rw [hit.2] at e
          exact List.mem_map.mpr ⟨_,List.mem_range.mpr b,by omega⟩
        exact False.elim (ne (by simp [train,hit])))
    simpa only [List.length_map,List.length_range] using h
  · have h := pulseCuts (wave W L) W ((List.range L).map (fun j => W-L+j)) (by
      intro j hj ne
      have low : W-L≤j := by
        apply Nat.le_of_not_gt
        intro e
        exact ne (by rw [wave,if_neg (by omega)])
      exact List.mem_map.mpr ⟨j-(W-L),List.mem_range.mpr (by omega),by omega⟩)
    simpa only [List.length_map,List.length_range] using h
#print axioms moments
#print axioms sparse
end Pulses
