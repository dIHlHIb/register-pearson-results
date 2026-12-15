import GridPin
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g r : List (Row G)} {D t M K : Nat}


theorem lowWindow (inj : Long d) (bd : Bounded d a) (low : Low d a)
    (cost : Controlled d a) (zero : a.base=0) : Window d a.f 7 := by
  have p := (shortMove bd low cost).2
  obtain ⟨j,b,⟨_,_,u⟩,z⟩ := p 255 0 (by decide) (by decide)
  rw [show j=7 by omega,zero,zero_add] at u
  have endStep (x : Nat) (small : x<203) :
      ∃ k, k≤7 ∧ 29*k≤x ∧ a.f x=mul d k+a.f 0 := by
    obtain ⟨k,m,⟨_,_,v⟩,y⟩ := p 255 x (by decide) (by omega)
    rw [zero,zero_add,u,show 7=k+(7-k) by omega,mul_add,add_assoc] at v
    exact ⟨7-k,by omega,by omega,(cancel _ _ _ v).symm⟩
  have get (x : Nat) : ∃ k, x≤255 →
      k≤7 ∧ 29*k≤x+0 ∧ x+0+24*7≤29*k+220 ∧ a.f x=mul d k+a.f 0 := by
    by_cases ok : x≤255
    · by_cases sm : x≤52
      · obtain ⟨k,m,y,v⟩ := endStep x (by omega)
        exact ⟨k,fun _ => ⟨m,by omega,by omega,v⟩⟩
      obtain ⟨i,n,⟨_,_,w⟩,h⟩ := p x 0 ok (by omega)
      rw [zero,zero_add] at w
      refine ⟨i,fun _ => ⟨n,?_,by omega,w⟩⟩
      by_cases near : x<203
      · obtain ⟨k,m,y,v⟩ := endStep x near
        have eq := cancelR _ _ _ (w.symm.trans v)
        have : i=k := Nat.le_antisymm (Nat.le_of_not_gt fun a => inj k i a (by omega) eq.symm)
          (Nat.le_of_not_gt fun a => inj i k a (by omega) eq)
        omega
      omega
    exact ⟨0,by omega⟩
  exact ⟨0,fun x => Classical.choose (get x),.inl ⟨rfl,rfl⟩,fun x => Classical.choose_spec (get x)⟩

theorem highStep {ρ : Nat} (small : ρ≤30) {f : Nat → Nat} (inj : Long d)
    (fill : IntervalRows.Filled 255 f)
    (label : ∀ x, x≤255 → a.f x=mul d (f x)+a.f 0)
    (rad : a.r≤ρ)
    (reverseCost : ∀ x y k, x≤255 → y≤255 → 1≤k → k≤2 → f y=f x+k → x+(ρ+1)*k≤y+ρ) :
    Phase 255 ρ d a.f := by
  have mono (x y : Nat) (hx : x≤255) (hy : y≤255) (lt : f x<f y) : x<y := by
    suffices ∀ n x, x≤255 → f x+n+1=f y → x<y from this (f y-f x-1) x hx (by omega)
    intro n
    induction n with
    | zero =>
      intro i hi e
      have := reverseCost i y 1 hi hy (by decide) (by decide) (by omega)
      simp only [Nat.mul_one,Nat.mul_succ] at this
      omega
    | succ n ih =>
      intro i hi e
      obtain ⟨z,hz,eq⟩ := fill.2.2 (f i+1) (by have := fill.2.1 y hy; omega)
      have := reverseCost i z 1 hi hz (by decide) (by decide) eq
      simp only [Nat.mul_one,Nat.mul_succ] at this
      have := ih z hz (by omega)
      omega
  have step (x y : Nat) (le : x≤y) (hy : y≤255) (near : y≤x+(ρ+1)) :
      a.f y=a.f x ∨ a.f y=d+a.f x := by
    have lower : f x≤f y := by
      apply Nat.le_of_not_gt
      intro lt
      have := mono y x hy (by omega) lt
      omega
    have upper : f y≤f x+1 := by
      apply Nat.le_of_not_gt
      intro gt
      obtain ⟨z,hz,eq⟩ := fill.2.2 (f x+2) (by have := fill.2.1 y hy; omega)
      have := reverseCost x z 2 (by omega) hz (by decide) (by decide) eq
      simp only [Nat.mul_one,Nat.mul_succ] at this
      by_cases same : f y=f x+2
      · have := reverseCost x y 2 (by omega) hy (by decide) (by decide) same
        omega
      have := mono z y hz hy (by omega)
      omega
    rw [label x (by omega),label y hy]
    rcases Nat.eq_or_lt_of_le lower with eq|lt
    · left; rw [eq]
    right
    rw [show f y=f x+1 by omega,mul,add_assoc]
  have per (i) (fit : i+(ρ+1)≤255) : a.f (i+(ρ+1))=d+a.f i := by
    rcases step i _ (by omega) fit (by omega) with eq|eq
    · exact (a.sep _ _ fit (by omega) eq).elim
    exact eq
  have two : d+d≠0 := by
    have ne := inj 0 2 (by decide) (by decide)
    simp only [mul,rightZero] at ne
    exact Ne.symm ne
  exact phaseTable (r:=ρ) (by omega) step per two

theorem highPhase {f : Nat → Nat} (inj : Long d)
    (fill : IntervalRows.Filled 255 f) (last : f 255=8)
    (label : ∀ x, x≤255 → a.f x=mul d (f x)+a.f 0)
    (rad : a.r≤28)
    (reverseCost : ∀ x y k, x≤255 → y≤255 → 1≤k → k≤2 → f y=f x+k → x+29*k≤y+28) :
    Window d a.f 8 := by
  obtain ⟨h,cap,phase⟩ := highStep (ρ:=28) (by decide) inj fill label rad reverseCost
  have same := cancelR _ _ _ ((phase 255 (by decide)).symm.trans (label _ (by decide)))
  rw [last] at same
  have small : h≤5 := by
    apply Nat.le_of_not_gt
    intro gt
    exact inj 8 _ (by omega) (by omega) same.symm
  refine ⟨h,fun x => (x+h)/29,.inr ⟨rfl,small⟩,fun x hx => ⟨?_,?_,?_,phase x hx⟩⟩ <;> dsimp only <;> omega

theorem highWindow (inj : Long d) (bd : ∀ a∈l++g, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a) (space : 7*l.length<g.length)
    (pos : 0<l.length) (sum : total (width d) g=8*g.length)
    (ok : Valid (l++g) D) (bill : 2*D=52*l.length+28*g.length) (m : a∈g) : Window d a.f 8 := by
  obtain ⟨b,p⟩ := expose m
  have len := p.length_eq
  rw [List.length_cons] at len
  have bg (i) (h : i∈g) := bd i (List.mem_append_right _ h)
  have sub (i) (h : i∈b) := p.mem_iff.mpr (List.mem_cons_of_mem _ h)
  obtain ⟨j,le,cap,u⟩ := supply (fun a h => bd a (List.mem_append_left _ h)) low
  obtain ⟨v,w,z,c⟩ := strongRefund inj bg high j (by omega)
  have full := pathAppend u z
  rw [opposite] at full
  have := ok _ _ full
  have eq : j=7*l.length := by omega
  have size := measure d b 8 (fun i h => highSize (bg i (sub i h)) (high i (sub i h)))
  have sa := highSize (bg a m) (high a m)
  rw [totalPerm (width d) p] at sum
  change width d a+total (width d) b=8*g.length at sum
  have rev (x y k : Nat) (sm : k≤2) (st : Step a (mul (-d) k) x y) : x+29*k≤y+28 := by
    obtain ⟨i,o,h,t⟩ := strongRefund inj (fun i m => bg i (sub i m)) (fun i m => high i (sub i m))
      (j-k) (by omega)
    have e := Path.cons st h
    rw [←mul_add, Nat.add_sub_of_le (show k≤j by omega)] at e
    have f := pathAppend u e
    rw [opposite] at f
    have := valid_perm (p.append_left l) ok _ _ f
    omega
  obtain ⟨wid,reg,_,f,fill,last,label⟩ := decoded inj (bg a m) (high a m).2
  have r := a.len
  have := rev a.hi a.lo 0 (by decide) ⟨a.fit,by have := a.fit; omega,by rw [mul,zero_add,a.eq]⟩
  apply highPhase inj fill (by omega) label (by omega)
  intro x y k hx hy _ sm move
  refine rev x y k sm ⟨hx,hy,?_⟩
  rw [reg.1,zero_add,label x hx,label y hy,move,Nat.add_comm (f x),mul_add,←add_assoc,
    ←add_assoc,add_comm (mul (-d) _),opposite,zero_add]

#print axioms lowWindow
#print axioms highWindow
end Slope.Grid
