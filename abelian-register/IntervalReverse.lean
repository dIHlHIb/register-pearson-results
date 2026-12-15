import IntervalPrice

namespace IntervalRows
variable {n s g j k : Nat} {l : List Row} {f : Row}
def Flat (n g : Nat) (f : Row) := ∃ x y, x≤n ∧ y≤n ∧ f x=f y ∧ y+(g-1)≤x

/-- Before the first value ≥ j, there are just j possible labels.
    If its predecessor by j is not close enough, the last j points
    sampled g apart plus that predecessor would have j+1 different labels. -/
theorem reverseGap (all : Filled n f) (no : ¬Flat n (g+1) f)
    (gp : 0<g) (jp : 0<j) (fit : j≤f n) :
    ∃ x y, x≤n ∧ y≤n ∧ f x+j=f y ∧ y+(g-1)≤x+g*j := by
  obtain ⟨y,high,first⟩ := RegisterLower.least (fun i => j≤f i) n fit
  have yn := first _ fit
  obtain ⟨z,zn,eq⟩ := all.2.2 (f y-j) (by have := all.2.1 y yn; omega)
  apply Classical.byContradiction
  intro fail
  have miss (x) (xn : x≤n) (same : f x=f z) : x+g*j<y+(g-1) :=
    Nat.lt_of_not_ge (fun le => fail ⟨x,y,xn,yn,by omega,le⟩)
  have far := miss z zn rfl
  have gj := Nat.mul_le_mul_left g (show 1≤j by omega)
  rw [Nat.mul_one] at gj
  let a := fun i => if i=j then z else y-1-g*i
  have span (i) (lt : i<j) : g*i+g≤g*j := by
    have := Nat.mul_le_mul_left g lt
    rwa [Nat.mul_succ] at this
  have before (i) (hi : i<j+1) : a i<y := by
    unfold a
    split <;> omega
  have small (i) (hi : i<j+1) : f (a i)<j :=
    Nat.lt_of_not_ge (fun bad => Nat.not_le_of_gt (before i hi) (first _ bad))
  let v : Nat → Fin j := fun i =>
    ⟨if h : i<j+1 then f (a i) else 0,by split; exact small i (by assumption); omega⟩
  have apart (i k : Nat) (ik : i<k) (hj : k<j+1) : v i≠v k := by
    intro e
    have eq' := congrArg Fin.val e
    simp only [v,dif_pos hj,dif_pos (show i<j+1 by omega)] at eq'
    have ai := before i (by omega)
    have ak := before k hj
    have room := span i (by omega)
    by_cases last : k=j
    · subst k
      have h := miss (a i) (by omega) (by simpa [a] using eq')
      rw [show a i=y-1-g*i by simp [a,show i≠j by omega]] at h
      omega
    have room' := span k (by omega)
    have step := Nat.mul_le_mul_left g ik
    rw [Nat.mul_succ] at step
    apply no
    exact ⟨a i,a k,by omega,by omega,eq',by
      simp only [a,if_neg last,if_neg (show i≠j by omega)]; omega⟩
  letI : NeZero j := ⟨by omega⟩
  letI : UniqueSum.Group (Fin j) := RegisterBridge.cyclicGroup _
  have bound := Nat.le_trans (Slope.imageLower v _ apart) (UniqueSum.bound _)
  change j+1≤ (RegisterBridge.cyclicGroup j).elems.length at bound
  rw [RegisterBridge.order] at bound
  omega

theorem reverseJump (all : Filled n f) (no : ¬Flat n g f)
    (gp : 0<g) (jp : 0<j) (fit : j≤f n) :
    ∃ x y, x≤n ∧ y≤n ∧ f x+j=f y ∧ y+(g-1)≤x+g*j :=
  reverseGap all (by
    rintro ⟨x,y,hx,hy,eq,gap⟩
    exact no ⟨x,y,hx,hy,eq,by omega⟩) gp jp fit

theorem idle (all : ∀ f∈l, Flat n g f) :
    ∃ x y p, Pick n l x p ∧ Pick n l y p ∧ y+(g-1)*l.length≤x := by
  induction l with
  | nil => exact ⟨0,0,0,.nil,.nil,by simp⟩
  | cons f l ih =>
    obtain ⟨x,y,p,a,b,c⟩ := ih (fun f hf => all f (by simp [hf]))
    obtain ⟨u,v,hu,hv,e,r⟩ := all f (by simp)
    have path := Pick.cons (f:=f) hv b
    rw [←e] at path
    exact ⟨_,_,_,.cons hu a,path,by rw [List.length_cons,Nat.mul_succ]; omega⟩

theorem supply (rect : n+1=g*s) (gp : 0<g) (hs : 2≤s)
    (all : ∀ f∈l, Filled n f) (low : ∀ f∈l, f n<s)
    (room : k≤width n l) :
    ∃ x y p j, Pick n l x (p+j) ∧ Pick n l y p ∧ k≤j ∧ j+1≤k+s ∧
      y+(g-1)*l.length+g*j≤x := by
  induction l generalizing k with
  | nil =>
    simp [width] at room
    subst k
    exact ⟨0,0,0,0,.nil,.nil,by omega,by omega,by simp⟩
  | cons f l ih =>
    have fill := all f (by simp)
    have small := low f (by simp)
    change k≤f n+width n l at room
    have rest := ih (k:=k) (fun f hf => all f (by simp [hf])) (fun f hf => low f (by simp [hf]))
    by_cases enough : k≤width n l
    · obtain ⟨x,y,p,j,a,b,lo,hi,c⟩ := rest enough
      obtain ⟨v,w,hv,hw,e,q⟩ := neutral fill
      have big : g-1≤n/(f n+1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have := Nat.mul_le_mul_left (g-1) (show f n+1≤s by omega)
        rw [Nat.sub_mul g _ s,Nat.one_mul] at this
        omega
      have path := Pick.cons (f:=f) hv a
      rw [e,←Nat.add_assoc] at path
      exact ⟨_,_,_,_,path,.cons hw b,lo,hi,by rw [List.length_cons,Nat.mul_succ]; omega⟩
    have all' : ∀ u∈f::l, Filled n u := all
    have take := top n (f::l)
    have can := cheap low
    have cost := Nat.mul_le_mul_left g can
    rw [Nat.mul_add,←Nat.mul_assoc,←rect,Nat.add_mul,Nat.one_mul] at cost
    refine ⟨_,_,0,width n (f::l),by rw [Nat.zero_add]; exact take,bottom all',?_,?_,?_⟩
    · exact room
    · change f n+width n l+1≤k+s; omega
    rw [Nat.sub_mul,Nat.one_mul]
    have hl := Nat.mul_le_mul_right (f::l).length (show 1≤g by omega)
    rw [Nat.one_mul] at hl
    omega
#print axioms reverseJump
#print axioms supply
end IntervalRows

namespace IntervalRows
variable {n s g j : Nat} {l : List Row}
theorem repay (gp : 0<g) (hs : 2≤s)
    (all : ∀ f∈l, Filled n f ∧ s≤f n) (need : ∃ f∈l, ¬Flat n g f)
    (lo : l.length≤j) (hi : j+1≤l.length+s) :
    ∃ x y p, Pick n l x p ∧ Pick n l y (p+j) ∧ y+(g-1)*l.length≤x+g*j := by
  obtain ⟨f,hf,nonflat⟩ := need
  obtain ⟨r,perm⟩ := Slope.expose hf
  have size := perm.length_eq
  rw [List.length_cons] at size
  have ff := all f hf
  obtain ⟨u,v,hu,hv,eq,cost⟩ := reverseJump ff.1 nonflat gp
    (show 0<j-r.length by omega) (by omega)
  have other (y) (hy : y∈r) : Filled n y ∧ 0<y n := by
    have h := all y (perm.mem_iff.mpr (by simp [hy]))
    exact ⟨h.1,by omega⟩
  obtain ⟨x,y,p,a,b,fee⟩ := loose other (Nat.le_refl _)
  have right := Pick.cons (f:=f) hv b
  rw [←eq,show f u+(j-r.length)+(p+r.length)=f u+p+j by omega] at right
  have scale := Nat.mul_le_mul_right r.length (show 1≤g by omega)
  rw [Nat.one_mul] at scale
  rw [Nat.mul_sub] at cost
  have := Nat.mul_le_mul_left g (show r.length≤j by omega)
  refine ⟨_,_,_,reorder perm.symm (.cons hu a),reorder perm.symm right,?_⟩
  rw [size,Nat.mul_succ,Nat.sub_mul,Nat.one_mul]
  omega
#print axioms repay
end IntervalRows
