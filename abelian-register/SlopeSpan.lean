import SlopeMatch

/-! From a common progression longer than half the ambient group, lift
    *every* strict improvement to a nonnegative integer. Adding one more
    row enlarges a covered interval by that row's maximum lift. -/
namespace Slope
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
variable {N : Nat} {G : Type} [Group G]

theorem mul_add (d : G) (i j : Nat) :
    mul d (i+j) = mul d i + mul d j := by
  induction i with
  | zero => simp [mul, zero_add]
  | succ i ih => rw [Nat.succ_add, mul, mul, ih, add_assoc]

private theorem shortCover (p : G → Prop) (v : List G)
    (h : ∀ x, p x → x ∈ v) : card p ≤ v.length := by
  classical
  unfold card
  suffices aux : ∀ s t : List G, s.Nodup → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length by
    apply aux _ _ (List.filter_sublist.nodup Group.nodup)
    exact fun x hx => h x (of_decide_eq_true (List.mem_filter.mp hx).2)
  intro s
  induction s with
  | nil => simp
  | cons x s ih =>
    intro t nd sub
    obtain ⟨n,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨u,w,rfl⟩ := List.append_of_mem (sub x (by simp))
    have tail := ih (u++w) nd' (by
      intro y hy
      have z : y ≠ x := by rintro rfl; contradiction
      have a := sub y (by simp [hy])
      simpa [z] using a)
    simp only [List.length_append,List.length_cons] at *
    omega

private theorem cover (a : RowN N G) (d : G) (n : Nat)
    (h : ∀ x, B a x → ∃ j, j ≤ n ∧ x = mul d j) : q a ≤ n := by
  have c := shortCover (B a) ((List.range (n+1)).map (mul d)) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := h x hx
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  simp only [List.length_map,List.length_range] at c
  unfold q
  omega

private theorem distinctZero {a : RowN N G} {d : G} (h : Straight a d) {j : Nat}
    (pos : 0 < j) (le : j ≤ q a) : mul d j ≠ 0 := by
  intro z
  have c := cover a d (q a-1) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (h.1 _).mp hx
    by_cases small : i < q a
    · exact ⟨i,by omega,rfl⟩
    · refine ⟨i-j,by omega,?_⟩
      have u := mul_add d (i-j) j
      rwa [Nat.sub_add_cancel (by omega),z,rightZero] at u)
  omega

/-- Each index can be reached by a nonempty sequence of strict improvements
    unless the index is zero. -/
def Span (l : List (RowN N G)) (d : G) (w : Nat) :=
  ∀ j, j ≤ w → ∃ k, Trail l (mul d j) k ∧ (0 < j → 0 < k)

theorem injSpan {l : List (RowN N G)} {d : G} {w : Nat}
    (s : Safe l) (h : Span l d w) (i j : Nat) (lt : i < j) (le : j ≤ w) :
    mul d i ≠ mul d j := by
  intro e
  obtain ⟨k,tk,p⟩ := h (j-i) (by omega)
  have z : mul d (j-i) = 0 := by
    apply cancel (mul d i)
    rw [← mul_add, Nat.add_sub_of_le (by omega),rightZero,e]
  rw [z] at tk
  have := s k tk
  have := p (by omega)
  omega

private theorem many (v : Nat → G) (n : Nat)
    (inj : ∀ i j, i<j → j<n → v i ≠ v j) (p : G → Prop)
    (out : ∀ i, i<n → ¬p (v i)) :
    card p+n ≤ card (fun x => p x ∨ ∃ i, i<n ∧ x=v i) := by
  induction n with
  | zero => exact UniqueSum.mono (fun x hx => Or.inl hx)
  | succ n ih =>
    let A := fun x => p x ∨ ∃ i, i<n ∧ x=v i
    let C := fun x => p x ∨ ∃ i, i<n+1 ∧ x=v i
    have u := ih (fun i j h hj => inj i j h (by omega)) (fun i hi => out i (by omega))
    have e : ¬ A (v n) := by
      rintro (e | ⟨i,hi,e⟩)
      · exact out n (by omega) e
      · exact inj i n hi (by omega) e.symm
    have sub : ∀ x, A x → C x := by
      rintro x (hx | ⟨i,hi,e⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨i,by omega,e⟩
    have b := inc sub e (Or.inr ⟨n,by omega,rfl⟩)
    unfold A C at b
    omega

theorem spanBudget {l : List (RowN N G)} {d : G} {w : Nat}
    (s : Safe l) (h : Span l d w) :
    w+1 ≤ (Group.elems (G:=G)).length := by
  have c := many (mul d) (w+1) (fun i j lt le => injSpan s h i j lt (by omega))
    (fun _ => False) (by simp)
  exact Nat.le_trans (by omega : w+1 ≤ card (fun _ : G => False) + (w+1))
    (Nat.le_trans c (bound _))

private theorem splitHalf {l : List (RowN N G)} {d : G} {w : Nat}
    (s : Safe l) (h : Span l d w) (big : (Group.elems (G:=G)).length < 2*(w+1)) (x : G) :
    ∃ i j, i ≤ w ∧ j ≤ w ∧ x + mul d i = mul d j := by
  apply Classical.byContradiction
  intro fail
  let p := fun g => False ∨ ∃ i, i<w+1 ∧ g=mul d i
  have a := many (mul d) (w+1) (fun i j lt le => injSpan s h i j lt (by omega))
    (fun _ => False) (by simp)
  have b := many (fun i => x + mul d i) (w+1)
    (fun i j lt le e => injSpan s h i j lt (by omega) (cancel _ _ _ e)) p (by
      rintro i hi (e | ⟨j,hj,e⟩)
      · exact e
      · exact fail ⟨i,j,by omega,by omega,e⟩)
  have t := Nat.le_trans b (bound _)
  change card (fun _ : G => False)+(w+1) ≤ card p at a
  omega

/-- A sum of independent nonnegative integer widths, one per row. -/
inductive Widths (d : G) : List (RowN N G) → Nat → Prop
  | nil : Widths d [] 0
  | cons {a : RowN N G} {l : List (RowN N G)} {n w : Nat} (low : q a ≤ n)
      (cap : ∀ x, B a x → ∃ i, i ≤ n ∧ x = mul d i)
      (more : Widths d l w) : Widths d (a::l) (n+w)

private theorem extendSpan {a : RowN N G} {l : List (RowN N G)} {d : G} {w n : Nat}
    (h : Span l d w) (reach : ∀ j, j ≤ n+w →
      ∃ i, i ≤ j ∧ j-i ≤ w ∧ B a (mul d i) ∧ (0<i → mul d i ≠ 0)) :
    Span (a::l) d (n+w) := by
  intro j hj
  obtain ⟨i,hi,hw,hb,nz⟩ := reach j hj
  -- Allow an overshoot of the last reachable index only if the maximum is attained.
  have fit : j-i ≤ w := by omega
  obtain ⟨k,t,p⟩ := h (j-i) fit
  by_cases z : i=0
  · subst i
    simp only [Nat.sub_zero] at t p
    exact ⟨k,Trail.skip t,p⟩
  · rw [show mul d j = mul d i + mul d (j-i) by
      rw [←mul_add,Nat.add_sub_of_le (by omega)]]
    exact ⟨k+1,Trail.take hb (nz (by omega)) t, by omega⟩

theorem straightSpan {l : List (RowN N G)} {d : G}
    (straight : ∀ a ∈ l, Straight a d) : Span l d (total q l) ∧ Widths d l (total q l) := by
  induction l with
  | nil =>
    simp only [total,List.map_nil,List.sum_nil]
    refine ⟨?_,Widths.nil⟩
    intro j hj
    obtain rfl : j=0 := by omega
    exact ⟨0,Trail.nil,by omega⟩
  | cons a l ih =>
    have h := straight a (by simp)
    obtain ⟨s,w⟩ := ih (fun b hb => straight b (by simp [hb]))
    change Span (a::l) d (q a+total q l) ∧ Widths d (a::l) (q a+total q l)
    refine ⟨extendSpan s ?_,Widths.cons (Nat.le_refl _) (fun x => (h.1 x).mp) w⟩
    intro j hj
    have hq : min j (q a) ≤ q a := Nat.min_le_right _ _
    exact ⟨min j (q a),by omega,by omega,(h.1 _).mpr ⟨_,hq,rfl⟩,fun p => distinctZero h p hq⟩

theorem liftCovered {a : RowN N G} {l : List (RowN N G)} {d : G} {w : Nat}
    (s : Safe (a::l)) (h : Span l d w)
    (fits : ∀ x, B a x → ∃ j, j ≤ w ∧ x=mul d j) :
    ∃ n, q a ≤ n ∧ (∀ x, B a x → ∃ i, i ≤ n ∧ x=mul d i) ∧ Span (a::l) d (n+w) := by
  have st : Safe l := safe_tail (l:=[a]) s
  let p := fun n => ∀ x, B a x → ∃ i, i≤n ∧ x=mul d i
  obtain ⟨n,cap,mini⟩ := RegisterLower.least p w fits
  have nw := mini w fits
  refine ⟨n,cover a d n cap,cap,?_⟩
  have last : B a (mul d n) := by
    apply Classical.byContradiction
    intro miss
    by_cases z : n=0
    · exact miss (Or.inl (by rw [z]; rfl))
    have z' := mini (n-1) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := cap x hx
      have ne : i ≠ n := by rintro rfl; contradiction
      exact ⟨i,by omega,rfl⟩)
    omega
  apply extendSpan h
  intro j hj
  by_cases e : n≤j
  · refine ⟨n,by omega,by omega,last,?_⟩
    exact fun pos eq => injSpan st h 0 n pos nw eq.symm
  · exact ⟨0,by omega,by omega,Or.inl rfl,by omega⟩

private theorem liftRow {a : RowN N G} {l : List (RowN N G)} {d : G} {w : Nat}
    (s : Safe (a::l)) (h : Span l d w) (big : (Group.elems (G:=G)).length < 2*(w+1)) :
    ∃ n, q a ≤ n ∧ (∀ x, B a x → ∃ i, i ≤ n ∧ x=mul d i) ∧ Span (a::l) d (n+w) := by
  have st : Safe l := safe_tail (l:=[a]) s
  have fits (x : G) (hx : B a x) : ∃ j, j ≤ w ∧ x=mul d j := by
    by_cases z : x=0
    · exact ⟨0,by omega,z⟩
    obtain ⟨i,j,hi,hj,e⟩ := splitHalf st h big x
    by_cases small : i ≤ j
    · refine ⟨j-i,by omega,cancel (mul d i) _ _ ?_⟩
      rw [add_comm _ x,e,←mul_add,Nat.add_sub_of_le small]
    · obtain ⟨k,tk,_⟩ := h (i-j) (by omega)
      have g : x + mul d (i-j) = 0 := by
        apply cancel (mul d j)
        rw [add_comm (mul d j),add_assoc,←mul_add,Nat.sub_add_cancel (by omega),e,rightZero]
      have t := Trail.take hx z tk
      rw [g] at t
      have := s (k+1) t
      omega
  exact liftCovered s h fits

theorem denseLift {bad good : List (RowN N G)} {d : G}
    (safe : Safe (bad ++ good)) (straight : ∀ a ∈ good, Straight a d)
    (big : (Group.elems (G:=G)).length < 2*(total q good+1)) :
    ∃ w, Widths d (bad ++ good) w ∧ w < (Group.elems (G:=G)).length := by
  suffices z : ∃ w, total q good ≤ w ∧ Widths d (bad ++ good) w ∧ Span (bad ++ good) d w by
    obtain ⟨w,_,widths,span⟩ := z
    exact ⟨w,widths,spanBudget safe span⟩
  induction bad with
  | nil =>
    obtain ⟨span,widths⟩ := straightSpan straight
    exact ⟨_,Nat.le_refl _,widths,span⟩
  | cons a bad ih =>
    obtain ⟨w,hw,widths,span⟩ := ih (safe_tail (l:=[a]) safe)
    obtain ⟨n,low,cap,h⟩ := liftRow (a:=a) safe span (by omega)
    exact ⟨n+w,by omega,Widths.cons low cap widths,h⟩

theorem lowRow {l : List (RowN N G)} {d : G} {w : Nat} (h : Widths d l w)
    (small : w < 8*l.length) :
    ∃ (a : RowN N G) (rest : List (RowN N G)) (j : Nat), l.Perm (a::rest) ∧ j≤7 ∧
      (∀ x, B a x → ∃ i, i≤j ∧ x=mul d i) ∧ j + total q rest < 8*l.length := by
  suffices z : total q l ≤ w ∧ (w < 8*l.length →
      ∃ (a : RowN N G) (rest : List (RowN N G)) (j : Nat), l.Perm (a::rest) ∧ j≤7 ∧
        (∀ x, B a x → ∃ i, i≤j ∧ x=mul d i) ∧ j + total q rest ≤ w) by
    obtain ⟨a,r,j,p,le,c,b⟩ := z.2 small
    exact ⟨a,r,j,p,le,c,by omega⟩
  clear small
  induction h with
  | nil => simp [total]
  | @cons a l n w low cap more ih =>
    have eq : total q (a::l) = q a + total q l := rfl
    have := ih.1
    refine ⟨by omega, ?_⟩
    intro bound
    by_cases cheap : n≤7
    · exact ⟨a,l,n,List.Perm.refl _,cheap,cap,by omega⟩
    · rw [List.length_cons] at bound
      obtain ⟨b,r,j,p,le,c,v⟩ := ih.2 (by omega)
      refine ⟨b,a::r,j,(p.cons a).trans (.swap _ _ _),le,c,?_⟩
      change j + (q a + total q r) ≤ n+w
      omega

/-- A dense interval with a uniquely represented zero forces the group
    to be generated by the interval's step. -/
theorem spanCyclic {l : List (RowN N G)} {d : G} {w : Nat}
    (s : Safe l) (h : Span l d w) (big : (Group.elems (G:=G)).length < 2*(w+1)) :
    ∀ x : G, ∃ j, j < (Group.elems (G:=G)).length ∧ x = mul d j := by
  let m := (Group.elems (G:=G)).length
  have rep : ∃ i j, i<j ∧ j≤m ∧ mul d i=mul d j := by
    apply Classical.byContradiction
    intro bad
    have c := many (mul d) (m+1)
      (fun i j lt le eq => bad ⟨i,j,lt,by omega,eq⟩) (fun _ => False) (by simp)
    have r := Nat.le_trans c (bound _)
    change _ ≤ m at r
    omega
  obtain ⟨u,v,lt,mv,eq⟩ := rep
  have z : mul d (v-u)=0 := by
    apply cancel (mul d u)
    rw [←mul_add,Nat.add_sub_of_le (by omega),rightZero,eq]
  have hi : w < v-u := by
    apply Nat.lt_of_not_ge
    intro le
    exact injSpan s h 0 (v-u) (by omega) le z.symm
  intro x
  obtain ⟨i,j,hi',hj,e⟩ := splitHalf s h big x
  by_cases order : i ≤ j
  · refine ⟨j-i,by change _ < m; omega,cancel (mul d i) _ _ ?_⟩
    rw [add_comm _ x,e,←mul_add,Nat.add_sub_of_le order]
  · refine ⟨v-u-(i-j),by change _ < m; omega,cancel (mul d i) _ _ ?_⟩
    rw [add_comm _ x,e,← mul_add,show i + (v-u-(i-j)) = (v-u)+j by omega,
      mul_add,z,zero_add]

#print axioms spanCyclic
#print axioms spanBudget
#print axioms denseLift
#print axioms lowRow
end Slope
