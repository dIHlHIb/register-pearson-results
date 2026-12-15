import BlockLift

/-! Each path is specified by its prefix values. The difference of two
    prefixes in forward order represents one nonempty consecutive block. -/
namespace Slope.Blocks
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {m : Nat} {G : Type} [Group G] {d : G} {a : RowN m G}
    {l : List (RowN m G)} {w : Nat}

structure Word (m : Nat) (G : Type) [Group G] where
  value : Nat → G
  simple : ∀ i j, i<j → j≤m → value i≠value j

def Word.row (v : Word m G) : RowN m G where
  f := v.value
  r := 0
  base := 0
  lo := 0
  hi := 0
  len := rfl
  fit := Nat.zero_le _
  eq := (zero_add _).symm
  sep := fun i j h lt => Ne.symm (v.simple j i (by omega) h)
  peak := fun i j h lt => by rw [zero_add]; exact Ne.symm (v.simple j i (by omega) h)
  strong := fun ne => False.elim (ne rfl)

theorem segment (v : Word m G) (x : G) :
    B v.row x ↔ x=0 ∨ ∃ i j, i<j ∧ j≤m ∧ v.value j=x+v.value i := by
  simp only [B,Step,Word.row,zero_add,Nat.add_zero]
  constructor
  · rintro (z|⟨j,i,⟨hj,_,eq⟩,lt⟩)
    · exact Or.inl z
    exact Or.inr ⟨i,j,lt,hj,eq⟩
  rintro (z|⟨i,j,lt,hj,eq⟩)
  · exact Or.inl z
  exact Or.inr ⟨j,i,⟨hj,by omega,eq⟩,lt⟩

noncomputable def index (d x : G) : Nat := by
  classical
  exact if h : ∃ j, x=mul d j then
    (RegisterLower.least (fun j => x=mul d j) h.choose h.choose_spec).choose else 0

private theorem locate {x : G} {n : Nat} (h : ∃ i, i≤n ∧ x=mul d i) :
    index d x≤n ∧ x=mul d (index d x) := by
  obtain ⟨i,hi,e⟩ := h
  have hit : ∃ j, x=mul d j := ⟨i,e⟩
  rw [index,dif_pos hit]
  have s := (RegisterLower.least (fun j => x=mul d j) hit.choose hit.choose_spec).choose_spec
  exact ⟨Nat.le_trans (s.2 i e) hi,s.1⟩

noncomputable def level (d : G) (a : RowN m G) (i : Nat) :=
  index d (delta (a.f i) (a.f 0))

def Ordered (d : G) (a : RowN m G) :=
  level d a 0=0 ∧ (∀ i, i≤m → a.f i=mul d (level d a i)+a.f 0) ∧
  (∀ i j, i<j → j≤m → level d a i<level d a j)

private theorem forwardZero (hz : a.r=0) (base : a.base=0) (i j : Nat)
    (ij : i<j) (jm : j≤m) : B a (delta (a.f j) (a.f i)) := by
  exact Or.inr ⟨j,i,⟨jm,by omega,by rw [base,zero_add,delta_spec]⟩,by omega⟩

private theorem label {n : Nat} (hz : a.r=0) (base : a.base=0)
    (cap : ∀ x, B a x → ∃ i, i≤n ∧ x=mul d i) (i : Nat) (im : i≤m) :
    level d a i≤n ∧ a.f i=mul d (level d a i)+a.f 0 := by
  have mem : B a (delta (a.f i) (a.f 0)) := by
    by_cases z : i=0
    · subst i; exact Or.inl ((delta_eq _ _ _).mpr (zero_add _).symm)
    exact forwardZero hz base 0 i (by omega) im
  obtain ⟨lo,eq⟩ := locate (cap _ mem)
  exact ⟨lo,(delta_eq _ _ _).mp eq⟩

private theorem limits (ws : Widths d l w) :
    total q l≤w ∧ (∀ x, Reach l x → ∃ i, i≤w ∧ x=mul d i) := by
  induction ws with
  | nil =>
    refine ⟨Nat.zero_le _,?_⟩
    rintro _ ⟨_,t⟩
    cases t
    exact ⟨0,by omega,rfl⟩
  | cons lo cap _ ih =>
    refine ⟨Nat.add_le_add lo ih.1,?_⟩
    rintro _ ⟨_,t⟩
    cases t with
    | skip p =>
      obtain ⟨i,hi,eq⟩ := ih.2 _ ⟨_,p⟩
      exact ⟨i,by omega,eq⟩
    | take h _ p =>
      obtain ⟨i,hi,rfl⟩ := cap _ h
      obtain ⟨j,hj,rfl⟩ := ih.2 _ ⟨_,p⟩
      exact ⟨i+j,by omega,(mul_add d i j).symm⟩

private theorem count (s : Safe l) (ws : Widths d l w) (run : Span l d w) :
    card (Reach l)=w+1 := by
  have upper : ∀ x, Reach l x → x ∈ (List.range (w+1)).map (mul d) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (limits ws).2 _ hx
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have z := shortCover _ _ upper
  rw [List.length_map,List.length_range] at z
  have sub : ∀ x, imageN (mul d) (w+1) x → Reach l x := by
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨k,t,_⟩ := run j (by omega)
    exact ⟨k,t⟩
  have := Nat.le_trans (imageLower (mul d) (w+1) (fun i j lt le =>
    injSpan s run i j lt (by omega))) (mono sub)
  omega

private theorem ordered (sz : 3≤m) (s : Safe l) (ws : Widths d l w)
    (run : Span l d w) (few : card (Reach l)<(m+1)*l.length)
    (zero : ∀ a∈l, a.r=0 ∧ a.base=0) :
    ∀ a∈l, Ordered d a := by
  have eligible : Eligible m l := by
    intro a h
    obtain ⟨hz,hb⟩ := zero a h
    have := basicLevels a
    simp only [hz,Nat.zero_add,Nat.div_one] at this
    exact ⟨this,fun e => ⟨hb,by simp [hz,e],by omega⟩⟩
  intro a h
  obtain ⟨t,p⟩ := expose h
  have rest := floorSize (l:=t) (m:=m) (fun b hb => eligible b (p.mem_iff.mpr (by simp [hb])))
  have len := p.length_eq
  rw [List.length_cons] at len
  have c := count s ws run
  have z := few
  rw [len,Nat.mul_succ,Nat.succ_mul m t.length] at z
  have full := (limits ws).1
  have szl : 1≤t.length := by
    have k := floorSize eligible
    rw [len,Nat.mul_succ] at k
    omega
  have prod := Nat.mul_le_mul_right (t.length-1) sz
  rw [Nat.mul_sub m,Nat.mul_one] at prod
  have mul := Nat.mul_le_mul_left m szl
  rw [Nat.mul_one] at mul
  have aux : t.length+m≤m*t.length+1 := by omega
  clear mul
  obtain ⟨hz,hb⟩ := zero a h
  cases Dual.widthsPerm p ws with
  | @cons _ _ n k _ cap wt =>
    have := (limits wt).1
    have small : 2*n≤n+k := by omega
    have point := label hz hb cap
    have zero0 := locate (d:=d) (x:=delta (a.f 0) (a.f 0)) (n:=0)
      ⟨0,Nat.le_refl _,(delta_eq _ _ _).mpr (zero_add _).symm⟩
    refine ⟨Nat.eq_zero_of_le_zero zero0.1,fun i hi => (point i hi).2,?_⟩
    intro i j lt le
    obtain ⟨u,hu,eq⟩ := cap _ (forwardZero hz hb i j lt le)
    have link := (delta_eq _ _ _).mp eq
    have nz : u≠0 := by
      intro z
      rw [z,mul,zero_add] at link
      exact a.sep j i le (by omega) link
    obtain ⟨ix,ex⟩ := point i (by omega)
    obtain ⟨jy,ey⟩ := point j le
    rw [ex,ey,←add_assoc,←mul_add] at link
    by_cases early : level d a j<u+level d a i
    · exact False.elim (injSpan s run _ _ early (by omega) (cancelR _ _ _ link))
    omega

noncomputable def weight (d : G) (l : List (RowN m G)) := total (fun a => level d a m) l

private theorem weightBound (ws : Widths d l w) (zero : ∀ a∈l, a.r=0 ∧ a.base=0) :
    weight d l≤w := by
  induction ws with
  | nil => exact Nat.le_refl _
  | @cons a l n k _ cap _ ih =>
    have h := zero a (by simp)
    exact Nat.add_le_add (label h.1 h.2 cap m (by omega)).1 (ih (fun a h => zero a (by simp [h])))

private theorem fit (ord : ∀ a∈l, Ordered d a) (zero : ∀ a∈l, a.r=0 ∧ a.base=0)
    (x : G) (hit : Reach l x) : ∃ i, i≤weight d l ∧ x=mul d i := by
  obtain ⟨_,t⟩ := hit
  induction t with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | @skip a l x k t ih =>
    obtain ⟨i,hi,rfl⟩ := ih (fun a h => ord a (by simp [h])) (fun a h => zero a (by simp [h]))
    exact ⟨i,by change i≤level d a m+weight d l; omega,rfl⟩
  | @take a l x y k h ne t ih =>
    obtain ⟨i,hi,rfl⟩ := ih (fun a h => ord a (by simp [h])) (fun a h => zero a (by simp [h]))
    obtain ⟨j,u,st,lt⟩ := h.resolve_left ne
    have start := zero a (by simp)
    obtain ⟨_,f,inc⟩ := ord a (by simp)
    have jm := st.1
    have bound : level d a j≤level d a m := by
      by_cases eq : j=m
      · rw [eq]; omega
      exact Nat.le_of_lt (inc j m (by omega) (by omega))
    have gap := inc u j (by omega) jm
    have eq := st.2.2
    rw [start.2,zero_add,f _ jm,f _ st.2.1,←add_assoc] at eq
    have hit : y=mul d (level d a j-level d a u) := by
      apply cancelR _ _ (mul d (level d a u))
      rw [←mul_add,Nat.sub_add_cancel (by omega)]
      exact cancelR _ _ _ eq.symm
    refine ⟨level d a j-level d a u+i,?_,by rw [hit,mul_add]⟩
    change _≤level d a m+weight d l
    omega

/-- The entire restricted sumset is an interval in a single direction,
    with each word strictly increasing in the resulting coordinates. -/
theorem interval (sz : 3≤m) (s : Safe l) (zero : ∀ a∈l, a.r=0 ∧ a.base=0)
    (few : card (Reach l)<(m+1)*l.length) :
    ∃ d, (∀ a∈l, Ordered d a) ∧
      card (Reach l)=weight d l+1 ∧
      (∀ i j, i<j → j≤weight d l → mul d i≠mul d j) ∧
      (∀ x, Reach l x ↔ ∃ i, i≤weight d l ∧ x=mul d i) := by
  have eligible : Eligible m l := by
    intro a h
    obtain ⟨hz,hb⟩ := zero a h
    have := basicLevels a
    simp only [hz,Nat.zero_add,Nat.div_one] at this
    exact ⟨this,fun e => ⟨hb,by simp [hz,e],by omega⟩⟩
  obtain ⟨d,w,ws,run⟩ := rectify s eligible sz few
  have ord := ordered sz s ws run few zero
  have le := weightBound ws zero
  obtain ⟨k,t,_⟩ := run w (by omega)
  obtain ⟨i,hi,e⟩ := fit ord zero _ ⟨k,t⟩
  have eq : w=weight d l := by
    by_cases lt : i<w
    · exact False.elim (injSpan s run _ _ lt (by omega) e.symm)
    omega
  have n := count s ws run
  subst w
  refine ⟨d,ord,n,injSpan s run,fun x => ⟨fit ord zero x,?_⟩⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨k,t,_⟩ := run j hj
  exact ⟨k,t⟩

def sums (words : List (Word m G)) := Reach (words.map Word.row)
def free (words : List (Word m G)) := Safe (words.map Word.row)
noncomputable def coordinate (d : G) (v : Word m G) (i : Nat) := level d v.row i

theorem words (sz : 3≤m) (v : List (Word m G)) (s : free v)
    (few : card (sums v)<(m+1)*v.length) :
    ∃ d : G, let w := (v.map (fun a => coordinate d a m)).sum
             (∀ a∈v, coordinate d a 0=0 ∧
               (∀ i, i≤m → a.value i=mul d (coordinate d a i)+a.value 0) ∧
               (∀ i j, i<j → j≤m → coordinate d a i<coordinate d a j)) ∧
             card (sums v)=w+1 ∧
             (∀ i j, i<j → j≤w → mul d i≠mul d j) ∧
             (∀ x, sums v x ↔ ∃ i, i≤w ∧ x=mul d i) := by
  obtain ⟨d,ord,n,inj,full⟩ := interval (l:=v.map Word.row) sz s (by
    intro a h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl⟩) (by rw [List.length_map]; exact few)
  have eq : weight d (v.map Word.row)=(v.map (fun a => coordinate d a m)).sum := by
    simp [weight,total,List.map_map,Function.comp_def,coordinate]
  rw [eq] at n inj full
  exact ⟨d,fun a h => ord _ (List.mem_map.mpr ⟨a,h,rfl⟩),n,inj,full⟩

#print axioms interval
#print axioms words
end Slope.Blocks
