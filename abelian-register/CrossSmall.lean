import CrossBase
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


/-- An upper bound on total row widths in excess of eight. -/
noncomputable def excess (d : G) (a : Row G) := width d a-8

theorem account (d : G) (l : List (Row G)) :
    8*l.length+total (excess d) l≤total (width d) l+total (burden d) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    change 8*(l.length+1)+(excess d a+total (excess d) l)≤
      width d a+total (width d) l+(burden d a+total (burden d) l)
    unfold excess burden at *
    omega

theorem minRent (bd : Bounded d a) (nh : ¬High d a) :
    31≤a.r+3*excess d a := by
  by_cases r : Rich d a
  · have low : width d a≤7 := r.1
    have := basicLevels a
    have := bd.1
    have lim : 8≤255/(a.r+1) → False := by omega
    have m : ¬8*(a.r+1)≤255 := fun b => lim ((Nat.le_div_iff_mul_le (by omega)).mpr b)
    omega
  have := (residue bd nh r).1
  unfold excess
  omega

theorem smallBound (bd : ∀ a∈l, Bounded d a) (nh : ∀ a∈l, ¬High d a) :
    31*l.length≤total RowN.r l+3*total (excess d) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := ih (fun b h => bd _ (by simp [h])) (fun b h => nh _ (by simp [h]))
    have := minRent (bd a (by simp)) (nh _ (by simp))
    change 31*(l.length+1)≤a.r+total RowN.r l+3*(excess d a+total (excess d) l)
    omega

theorem smallRad (bd : ∀ a∈l, Bounded d a) (nh : ∀ a∈l, ¬High d a)
    (sum : total (excess d) l≤2) (rad : total RowN.r l≤31*l.length)
    (a : Row G) (m : a∈l) : a.r≤37 ∧ width d a≤10 := by
  obtain ⟨r,p⟩ := expose m
  have sub (b) (h : b∈r) := p.mem_iff.mpr (List.mem_cons_of_mem a h)
  have := smallBound (fun b h => bd _ (sub b h)) (fun b h => nh _ (sub b h))
  rw [totalPerm _ p] at sum
  rw [totalPerm _ p,p.length_eq] at rad
  change width d a-8+total (excess d) r≤2 at sum
  change a.r+total RowN.r r≤31*(r.length+1) at rad
  omega

theorem takePay (d : G) (l : List (Row G)) (bd : ∀ a∈l, Bounded d a)
    (small : ∀ a∈l, width d a≤10) (zero : ∀ a∈l, a.base=0)
    (nh : ∀ a∈l, ¬High d a) :
    ∃ j u v, Raw l (mul (-d) j) u v ∧ j≤9*total (excess d) l ∧ 31*l.length+v+(if total bonus l=0 then 0 else 1)≤u+32*j := by
  induction l with
  | nil => exact ⟨0,0,0,.nil,Nat.le_refl _,by simp [total]⟩
  | cons a l ih =>
    obtain ⟨j,u,v,t,p,q⟩ := ih (fun b h => bd b (by simp [h])) (fun b h => small b (by simp [h]))
      (fun b h => zero b (by simp [h])) (fun b h => nh b (by simp [h]))
    have rent := minRent (bd a (by simp)) (nh _ (by simp))
    rw [List.length_cons,
      show total (excess d) (a::l)=excess d a+total (excess d) l from rfl,
      show total bonus (a::l)=bonus a+total bonus l from rfl,bonus]
    by_cases short : a.r≤30
    · obtain ⟨m,x,y,r,w,hx,hy,z,e⟩ := double short (bd a (by simp)).2
      have := small a (by simp)
      have path := Raw.cons (a:=a) hx hy e t
      rw [←mul_add] at path
      exact ⟨_,_,_,path,by omega,by split <;> split at q <;> omega⟩
    have len := a.len
    have h := a.fit
    have path := Raw.cons (a:=a) h (by omega : a.lo≤255) (by
      rw [←zero a (by simp)]; exact a.eq : a.f a.hi=0+a.f a.lo) t
    rw [zero_add] at path
    exact ⟨_,_,_,path,by omega,by split <;> split at q <;> omega⟩

#print axioms takePay


theorem smallFinish (inj : Long d) (bd : ∀ a∈l++r, Bounded d a)
    (nh : ∀ a∈l, ¬High d a) (zero : ∀ a∈l, a.base=0)
    (sum : total (excess d) l≤2) (small : ∀ a∈l, width d a≤10)
    (full : ∀ a∈r, Full 7 31 a d) (plenty : 3≤r.length)
    (ok : Valid (l++r) D) (root : bases (l++r)=0)
    (bill : 2*D=31*(l++r).length) (rad : total RowN.r (l++r)≤2*D) :
    ∀ a∈l++r, Phase 255 31 d a.f := by
  have lo (a) (m : a∈l) := bd _ (List.mem_append_left r m)
  have short (i j) (lt : i<j) (le : j≤14) := inj i j lt (by omega)
  have prepay (i) (le : i≤18) := fullPathFromZero (by decide) (by decide)
    short full i (by omega)
  obtain ⟨j,u,v,s,q,t⟩ := takePay _ _ lo small zero nh
  have path := rawAppend s (prepay j (by omega))
  rw [add_comm,opposite] at path
  have cost := rawCost ok root path
  rw [List.length_append] at bill
  have base : total bonus l=0 := by split at t <;> omega
  have pay (a) (m : a∈l++r) : 31≤a.r := by
    rcases List.mem_append.mp m with h|h
    · obtain ⟨b,p⟩ := expose h
      rw [totalPerm _ p] at base
      change 31-a.r+total bonus b=0 at base
      omega
    exact Nat.le_of_eq (full a h).1.symm
  have exactR (a) (m : a∈l++r) : a.r=31 :=
    Nat.le_antisymm ((totalEq pay).2 (by rw [List.length_append]; omega) a m) (pay a m)
  intro a m
  rcases List.mem_append.mp m with h|h
  · have eq := exactR a (List.mem_append_left _ h)
    have cap := (lo a h).2
    apply shape (Nat.le_of_eq eq) _ cap
      (by simpa only [mul,rightZero] using Ne.symm (inj 0 2 (by decide) (by decide)))
    intro x y i hx hy hi e
    obtain ⟨b,p⟩ := expose h
    have aux (t : List (Row G)) (sub : ∀ c∈t, c∈l) : ∃ u v, Raw t 0 u v ∧ u=v+31*t.length := by
      induction t with
      | nil => exact ⟨0,0,.nil,rfl⟩
      | cons c t ih =>
        have mem := sub c (by simp)
        have z := exactR c (List.mem_append_left _ mem)
        have g := c.eq
        rw [zero _ mem] at g
        have := c.fit
        have := c.len
        obtain ⟨p1,q1,path,price⟩ := ih (fun a ma => sub _ (by simp [ma]))
        have s := Raw.cons (a:=c) c.fit (by omega : c.lo≤255) g path
        rw [zero_add] at s
        exact ⟨_,_,s,by simp only [List.length_cons]; omega⟩
    have := small _ h
    have len := p.length_eq
    rw [List.length_cons] at len
    have t := aux b (fun c hc => p.mem_iff.mpr (List.mem_cons_of_mem _ hc))
    obtain ⟨u,v,t,z⟩ := t
    have lead := Raw.cons (a:=a) hx hy e t
    rw [rightZero] at lead
    have combined := rawAppend lead (prepay i (by omega))
    rw [add_comm,opposite] at combined
    have perm := p.append_right r
    have := rawCost (valid_perm perm ok) (by rwa [←basesPerm perm]) combined
    omega
  exact ⟨0,by decide,fun x hx => by simpa using fullTable (by decide) (by decide) short (full a h) x hx⟩


theorem nearCase (inj : Long d) (gen : Generates d)
    (bd : ∀ a∈l++r, Bounded d a) (nh : ∀ a∈l, ¬High d a)
    (rich : ∀ a∈r, Rich d a) (sum : total (excess d) l≤2) (big : 13≤r.length)
    (ok : Valid (l++r) D) (root : bases (l++r)=0)
    (bill : 2*D=31*(l++r).length) (rad : total RowN.r (l++r)≤2*D)
    (cap : total (width d) (l++r)<(elems (G:=G)).length) :
    ∀ a∈l++r, Phase 255 31 d a.f := by
  have below (a) (ha : a∈r) : width d a≤7 := (rich _ ha).1
  have out (a) (m : a∈l++r) : ¬High d a := by
    rcases List.mem_append.mp m with u|u
    · exact nh _ u
    intro h
    have := highSize (bd a m) h
    have := below a u
    omega
  have noEx (v : List (Row G)) (sub : ∀ a∈v, a∈r) : total (excess d) v=0 := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      have := below a (sub _ (by simp))
      have := ih (fun b h => sub _ (by simp [h]))
      change width d a-8+total (excess d) v=0; omega
  have lim : total (excess d) (l++r)≤2 := by rw [addTotal,noEx r (by simp)]; omega
  have ext := smallRad bd out lim (by omega)
  have zero := vanish (fun a h => baseIndex (bd _ h) inj (ext a h).1 (ext a h).2) gen root cap
  obtain ⟨r1,r2,p,a1,a2⟩ := cut (fun a : Row G => a.r≠31) r
  have perm : (l++r).Perm ((l++r1)++r2) := by rw [List.append_assoc]; exact p.append_left _
  have totalR (v : List (Row G)) (sub : ∀ a∈v, a∈r) (k : Nat)
      (extra : ∀ a∈v, k=31 ∨ k=32 ∧ a.r≠31) : k*v.length≤total RowN.r v := by
    induction v with
    | nil => simp [total]
    | cons a v ih =>
      have idx := List.mem_append_right l (sub a (by simp))
      have t := minRent (bd a idx) (out a idx)
      unfold excess at t
      have := below _ (sub a (by simp))
      have := extra a (by simp)
      have := ih (fun a m => sub _ (by simp [m])) (fun a m => extra _ (by simp [m]))
      change k*(v.length+1)≤a.r+total RowN.r v
      rw [Nat.mul_succ]; omega
  have b1 (a) (m : a∈r1) := p.mem_iff.mpr (List.mem_append_left _ m)
  have b2 (a) (m : a∈r2) := p.mem_iff.mpr (List.mem_append_right _ m)
  have plenty : 3≤r2.length := by
    have := totalR _ b1 32 (fun a m => .inr ⟨rfl,a1 _ m⟩)
    have := totalR _ b2 31 (fun _ _ => .inl rfl)
    have := smallBound (l:=l) (fun a h => bd a (List.mem_append_left _ h)) nh
    have t := rad
    rw [addTotal,totalPerm _ p,addTotal] at t
    rw [List.length_append,p.length_eq,List.length_append] at bill
    rw [p.length_eq,List.length_append] at big
    omega
  have full (a) (m : a∈r2) : Full 7 31 a d := by
    have ra : a.r=31 := Classical.byContradiction (a2 _ m)
    obtain ⟨_,reg,st,_⟩ := decoded inj (bd _ (List.mem_append_right _ (b2 _ m))) (rich a (b2 _ m)).2.1
    exact ⟨ra,by rw [reg.2.1,ra],reg,st⟩
  have sub (a) (h : a∈l++r1) := perm.mem_iff.mpr (List.mem_append_left _ h)
  have h := smallFinish inj (fun a h => bd _ (perm.mem_iff.mpr h))
    (fun a h => out a (sub _ h)) (fun a h => zero a (sub _ h))
    (by rw [addTotal,noEx _ b1]; omega) (fun a h => (ext a (sub _ h)).2) full plenty
    (valid_perm perm ok) (by rwa [←basesPerm perm]) (by rwa [←perm.length_eq])
    (by rwa [←totalPerm _ perm])
  exact fun a m => h _ (perm.mem_iff.mp m)

#print axioms nearCase

end Slope.Grid
