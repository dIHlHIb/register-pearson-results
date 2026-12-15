import AxisBase
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}

theorem emptySize {P : G → Prop} (h : ∀ x, ¬P x) : card P=0 := by
  classical
  unfold card
  simp [h]

theorem packCount {α : Type} (P : G → Prop) (f : α → Nat → G) {n : Nat}
    (l : List α) (nd : l.Nodup)
    (hi : ∀ x∈l, ∀ a, a<n → P (f x a))
    (inj : ∀ x∈l, ∀ y∈l, ∀ a b, a<n → b<n → f x a=f y b → x=y ∧ a=b) :
    l.length*n ≤ card P := by
  induction l generalizing P with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have z : x ∈ x::l := by simp
    have step (a : α) (e : a∈l) : a ∈ x::l := List.mem_cons_of_mem _ e
    let U := Slope.imageN (f x) n
    let V := fun v => P v ∧ ¬U v
    have a : n≤card U := Slope.imageLower _ _ (fun i j ij jn e =>
      (Nat.ne_of_lt ij) (inj x z x z i j (by omega) jn e).2)
    have b : l.length*n≤card V := by
      apply ih V nd _ (fun y hy w hw => inj y (step _ hy) w (step _ hw))
      intro y hy j hj
      refine ⟨hi y (step _ hy) j hj,?_⟩
      rintro ⟨i,il,eq⟩
      exact ne ((inj x z y (step _ hy) i j il hj eq.symm).1.symm ▸ hy)
    have c := inclExcl U V
    have d := mono (A:=fun v => U v ∨ V v) (B:=P) (by
      rintro v (⟨i,il,rfl⟩|h)
      · exact hi x z i il
      exact h.1)
    have e := emptySize (P:=fun v => U v ∧ V v) (fun _ h => h.2.2 h.1)
    rw [List.length_cons,Nat.succ_mul]; omega

def Apart (g : G) (u : Nat) (l : List G) :=
  ∀ x∈l, ∀ y∈l, ∀ z : Int, z.natAbs≤12*u → x=y+shift g z → x=y

def Near (g : G) (u : Nat) (l : List G) (x : G) :=
  ∃ y ∈ l, ∃ z : Int, z.natAbs≤12*u ∧ x=y+shift g z

variable {l : List G}
theorem slide {a b : Int} (e : x+shift g a=y+shift g b) :
    x=y+shift g (b-a) := by
  apply cancelR _ _ (shift g a)
  rw [add_assoc,←shiftAdd,Int.sub_add_cancel,e]

theorem separate (d : Axis S g u) (p : Apart g u l) (hx : x∈l) (hy : y∈l)
    {a b : Int} (ab : (b-a).natAbs≤12*u) (e : x+shift g a=y+shift g b) :
    x=y ∧ a=b := by
  have t := slide e
  have j := p x hx y hy _ ab t
  subst y
  have r := d.inject ab (cancel x _ _ (t.symm.trans (rightZero x).symm))
  exact ⟨rfl,by omega⟩

theorem crowded (a : Centered S) (d : Axis S g u) (p : Apart g u l) (nd : l.Nodup)
    (fit : ∀ x∈l, Ball S u x) (small : card (Ball S (20*u)) ≤ 12*(u*u))
    (hu : 0<u) : l.length ≤ u := by
  have z := packCount (Ball S (20*u)) (fun x i => x+shift g i) (n:=12*u+1) l nd
    (fun x hx i h => Ball.mono a (by omega : u+(i:Int).natAbs≤20*u)
      ((fit x hx).add (Ball.shiftMem a d.1 i))) (by
        intro x hx y hy i j ilo jlo eq
        have e := separate d p hx hy (a:=i) (b:=j) (by omega) eq
        exact ⟨e.1,by omega⟩)
  by_cases t : l.length≤u
  · exact t
  have h := Nat.mul_le_mul_right (12*u+1) (show u≤l.length by omega)
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm u 12,Nat.mul_assoc] at h
  omega
#print axioms crowded
structure Net (S : G → Prop) (g : G) (u : Nat) (l : List G) : Prop where
  sym : Centered S
  pos : 0<u
  axis : Axis S g u
  base : (0:G)∈l
  nd : l.Nodup
  sep : Apart g u l
  fit : ∀ x∈l, Ball S u x
  close : ∀ x∈l, ∀ s, S s → Near g u l (s+x)

theorem growNet (a : Centered S) (d : Axis S g u)
    (small : card (Ball S (20*u)) ≤ 12*(u*u)) (hu : 0<u) (n : Nat)
    (size : n+l.length>u) (base : (0:G)∈l) (p : Apart g u l) (nd : l.Nodup)
    (fit : ∀ x∈l, Ball S (l.length-1) x) (short : l.length≤u+1) : ∃ r, Net S g u r := by
  induction n generalizing l with
  | zero =>
    have := crowded a d p nd (fun x hx => Ball.mono a (by omega) (fit x hx)) small hu
    omega
  | succ n ih =>
    have t : l.length≤u := crowded a d p nd
      (fun x hx => Ball.mono a (by omega) (fit x hx)) small hu
    by_cases done : ∀ x∈l, ∀ s, S s → Near g u l (s+x)
    · exact ⟨l,a,hu,d,base,nd,p,fun x hx => Ball.mono a (by omega) (fit x hx),done⟩
    have bad : ∃ x∈l, ∃ s, S s ∧ ¬Near g u l (s+x) := by
      apply Classical.byContradiction
      intro e
      exact done (fun x hx s hs => Classical.byContradiction fun f => e ⟨x,hx,s,hs,f⟩)
    obtain ⟨x,hx,s,hs,out⟩ := bad
    have ne : s+x∉l := fun h => out ⟨_,h,0,by simp,by rw [shift0,rightZero]⟩
    apply ih (l:=(s+x)::l) (by rw [List.length_cons]; omega)
      (List.mem_cons_of_mem _ base) _ (List.nodup_cons.mpr ⟨ne,nd⟩) _
      (by rw [List.length_cons];omega)
    · intro y hy w hw z hz e
      rcases List.mem_cons.mp hy with rfl|h
      · rcases List.mem_cons.mp hw with rfl|h'
        · rfl
        exact (out ⟨_,h',_,hz,e⟩).elim
      rcases List.mem_cons.mp hw with rfl|h'
      · apply False.elim
        apply out
        refine ⟨_,h,-z,by omega,?_⟩
        rw [e,add_assoc,←shiftAdd,Int.add_right_neg,shift0,rightZero]
      exact p _ h _ h' z hz e
    · intro y hy
      rw [List.length_cons,Nat.add_sub_cancel]
      rcases List.mem_cons.mp hy with rfl|h
      · have := List.length_pos_of_mem hx
        exact Ball.mono a (by omega) (Ball.cons hs (fit _ hx))
      exact Ball.mono a (by omega) (fit _ h)

theorem findNet (a : Centered S) (d : Axis S g u)
    (small : card (Ball S (20*u)) ≤ 12*(u*u)) (hu : 0<u) : ∃ l, Net S g u l :=
  growNet a d small hu u (l:=[0]) (by simp) (by simp)
    (by simp [Apart]) (by simp) (by simp; exact Ball.zero) (by simp)

#print axioms findNet
end RegisterLimit
