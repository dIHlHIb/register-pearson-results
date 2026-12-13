import SlopeLocal
namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

/-- Outside the closed peak interval neither endpoint label can occur. -/
private theorem isolated (a : RowN N G) (x : Nat) (fit : x≤N) (out : x<a.lo ∨ a.hi<x) :
    a.f x≠a.f a.lo ∧ a.f x≠a.f a.hi := by
  have len := a.len
  rcases out with left|right
  · refine ⟨?_,Ne.symm (a.sep a.hi x a.fit (by omega))⟩
    intro eq
    exact a.peak a.hi x a.fit (by omega) (by rw [eq,a.eq])
  · refine ⟨a.sep x a.lo fit (by omega),?_⟩
    intro eq
    exact a.peak x a.lo fit (by omega) (eq.trans a.eq)

/-- Put down equally spaced samples after deleting the entire peak interval;
    reinserting the two endpoints yields one more distinct label than the budget. -/
private theorem packPeak {a : RowN N G} (ne : a.base≠0)
    (large : 2≤q a) (room : q a*a.r+2≤N) (o : Nat) (left : o≤a.lo)
    (right : a.hi<o+(N-a.r)) (cap : o+(N-a.r)≤N+1) :
    ∃ p : Nat → Nat,
      (∀ i, i<q a+1 → o≤p i ∧ p i<o+(N-a.r)) ∧
      ∀ i j, i<j → j<q a+1 → a.f (p i)≠a.f (p j) := by
  let z := fun i => o+i*a.r
  let outside := fun i => if z i<a.lo then z i else z i+(a.r+1)
  have len := a.len
  have limit : (q a-2)*a.r+2*a.r=q a*a.r := by
    rw [←Nat.add_mul,Nat.sub_add_cancel large]
  have outsideFit {i : Nat} (hi : i<q a-1) :
      o≤outside i ∧ outside i<o+(N-a.r) ∧ (outside i<a.lo ∨ a.hi<outside i) := by
    have le := Nat.mul_le_mul_right a.r (show i≤q a-2 by omega)
    unfold outside z
    split <;> omega
  have spread {i j : Nat} (ij : i<j) : outside i+a.r≤outside j := by
    have h := Nat.mul_le_mul_right a.r ij
    rw [Nat.succ_mul] at h
    unfold outside z
    split <;> split <;> omega
  let p : Nat → Nat
    | 0 => a.lo
    | 1 => a.hi
    | i+2 => outside i
  refine ⟨p,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨left,by change a.lo<_; omega⟩
    | succ i =>
      cases i with
      | zero => exact ⟨by change o≤a.hi; omega,right⟩
      | succ i =>
        obtain ⟨lo,hi,_⟩ := outsideFit (i:=i) (by omega)
        exact ⟨lo,hi⟩
  · intro i j ij jn
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have eq : i=0 := by omega
        subst i
        exact Ne.symm (a.strong ne a.hi a.lo a.fit (by omega))
      | succ j =>
        obtain ⟨_,bound,out⟩ := outsideFit (i:=j) (by omega)
        have special := isolated a (outside j) (by omega) out
        cases i with
        | zero => exact Ne.symm special.1
        | succ i =>
          cases i with
          | zero => exact Ne.symm special.2
          | succ i => exact Ne.symm (a.strong ne (outside j) (outside i) (by omega)
              (spread (by omega)))

private theorem noPacking (a : RowN N G) (p : Nat → Nat)
    (dist : ∀ i j, i<j → j<q a+1 → a.f (p i)≠a.f (p j))
    (side : (∀ i, i<q a+1 → p i+a.r<N) ∨
      (∀ i, i<q a+1 → a.r<p i ∧ p i≤N)) : False := by
  have obstruction (v : Nat → G) (inside : ∀ i, i<q a+1 → B a (v i) ∧ v i≠0)
      (apart : ∀ i j, i<j → j<q a+1 → v i≠v j) : False := by
    have s (x) : imageN v (q a+1) x → B a x := by
      rintro ⟨i,hi,rfl⟩; exact (inside i hi).1
    have edge := inc (g:=(0:G)) s (by
      rintro ⟨i,hi,eq⟩; exact (inside i hi).2 eq.symm) (Or.inl rfl)
    rw [cardB] at edge
    have := imageLower v (q a+1) apart
    omega
  rcases side with front|back
  · let v := fun i => delta (a.f N) (a.base+a.f (p i))
    refine obstruction v ?_ ?_
    · intro i hi
      have h := front i hi
      refine ⟨Or.inr ⟨N,p i,⟨by omega,by omega,(delta_spec _ _).symm⟩,h⟩,?_⟩
      intro zero
      have eq := (delta_eq _ _ _).mp zero
      rw [zero_add] at eq
      exact a.peak N (p i) (by omega) h eq
    · intro i j ij jn eq
      have ei : v i+(a.base+a.f (p i))=a.f N := delta_spec _ _
      have ej : v j+(a.base+a.f (p j))=a.f N := delta_spec _ _
      rw [eq] at ei
      exact dist i j ij jn (RegisterLower.cancel _ _ _ (RegisterLower.cancel _ _ _ (ei.trans ej.symm)))
  · let v := fun i => delta (a.f (p i)) (a.base+a.f 0)
    refine obstruction v ?_ ?_
    · intro i hi
      obtain ⟨lo,fit⟩ := back i hi
      refine ⟨Or.inr ⟨p i,0,⟨fit,by omega,(delta_spec _ _).symm⟩,by omega⟩,?_⟩
      intro zero
      have eq := (delta_eq _ _ _).mp zero
      rw [zero_add] at eq
      exact a.peak (p i) 0 fit (by omega) eq
    · intro i j ij jn eq
      have ei : v i+(a.base+a.f 0)=a.f (p i) := delta_spec _ _
      have ej : v j+(a.base+a.f 0)=a.f (p j) := delta_spec _ _
      rw [eq] at ei
      exact dist i j ij jn (ei.symm.trans ej)

private theorem noThree {a : RowN N G} (two : q a=2) (x y z : Nat)
    (xy : x≤y) (yz : y≤z) (side : z+a.r<N ∨ (a.r<x ∧ z≤N))
    (first : a.f x≠a.f y) (last : a.f y≠a.f z) (outer : a.f x≠a.f z) : False := by
  let p := fun i : Nat => if i=0 then x else if i=1 then y else z
  have dist (i j : Nat) (ij : i<j) (bound : j<q a+1) : a.f (p i)≠a.f (p j) := by
    have cases : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact first
    · exact outer
    · exact last
  apply noPacking a p dist
  rcases side with early|late
  · left; intro i _; unfold p; split <;> (try split) <;> omega
  · right; intro i _; unfold p; split <;> (try split) <;> omega

theorem peakAll {a : RowN N G} (large : 2≤q a) (full : q a=N/(a.r+1)) : a.base=0 := by
  apply Classical.byContradiction
  intro ne
  have prod := Nat.div_mul_le_self N (a.r+1)
  have baseRoom := Nat.mul_le_mul_right (a.r+1) large
  rw [←full] at prod
  have twice : 2*(a.r+1)≤N := Nat.le_trans baseRoom prod
  rw [Nat.mul_add,Nat.mul_one] at prod
  have room : q a*a.r+2≤N := by omega
  have len := a.len
  have fit := a.fit
  by_cases early : a.hi<N-a.r
  · obtain ⟨p,bounds,dist⟩ := packPeak ne large room 0 (Nat.zero_le _) (by omega) (by omega)
    exact noPacking a p dist (Or.inl (fun i hi => by have := (bounds i hi).2; omega))
  by_cases late : a.r<a.lo
  · obtain ⟨p,bounds,dist⟩ := packPeak ne large room (a.r+1) late (by omega) (by omega)
    exact noPacking a p dist (Or.inr (fun i hi => by have := bounds i hi; omega))
  have two : q a=2 := by
    by_cases more : 3≤q a
    · have bound := Nat.mul_le_mul_right (a.r+1) more
      rw [Nat.mul_add (q a),Nat.mul_one] at bound
      omega
    · omega
  have lo := isolated a 0 (Nat.zero_le _) (Or.inl (by omega))
  have hi := isolated a N (Nat.le_refl _) (Or.inr (by omega))
  let z := a.r+1
  have zp : a.f z≠a.f 0 := a.sep z 0 (by unfold z; omega) (by unfold z; omega)
  have zn : a.f N≠a.f z := a.sep N z (Nat.le_refl _) (by unfold z; omega)
  have left : a.f a.lo=a.f z := by
    apply Classical.byContradiction
    intro neq
    exact noThree two 0 a.lo z (Nat.zero_le _) (by unfold z; omega)
      (Or.inl (by unfold z; omega)) lo.1 neq zp.symm
  have right : a.f z=a.f a.hi := by
    apply Classical.byContradiction
    intro neq
    exact noThree two z a.hi N (by unfold z; omega) fit
      (Or.inr ⟨by unfold z; omega,Nat.le_refl _⟩) neq hi.2.symm zn.symm
  exact a.strong ne a.hi a.lo fit (by omega) (left.trans right).symm

theorem peakZero {a : RowN N G} (sm : 3*a.r+2≤N) (full : q a=N/(a.r+1)) : a.base=0 := by
  apply peakAll _ full
  rw [full]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

#print axioms peakAll
#print axioms peakZero
end Slope
