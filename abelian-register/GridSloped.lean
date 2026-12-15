import GridWindow
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g r : List (Row G)} {D t M K : Nat}

open Counting RegisterLower
variable {e : Code G}

private theorem reset (z : ∀ a∈l, ∃ i, i≤7 ∧ a.base=mul (-d) i)
    (h : ∀ a∈g, a.base=0) :
    ∃ i, i≤7*l.length ∧ bases (l++g)=mul (-d) i ∧ (i=0 → ∀ a∈l, a.base=0) := by
  induction l with
  | nil =>
    refine ⟨0,by simp,?_,by simp⟩
    rw [List.nil_append,mul]
    induction g with
    | nil => rfl
    | cons a b ih =>
      rw [bases,h a (by simp),zero_add]
      exact ih (fun i m => h i (by simp [m]))
  | cons a l ih =>
    obtain ⟨i,le,eq⟩ := z a (by simp)
    obtain ⟨j,b,e,r⟩ := ih (fun a m => z a (by simp [m]))
    refine ⟨i+j,by simp; omega,?_,?_⟩
    · rw [List.cons_append,bases,eq,e,mul_add]
    intro zero c hc
    rcases List.mem_cons.mp hc with rfl|m
    · rw [eq,show i=0 by omega,mul]
    exact r (by omega) c m

noncomputable def slots (d : G) (f : Nat → G) : Nat := by
  classical
  exact if f 255=mul d 8+f 0 then 8 else 7

theorem windowSlots {f : Nat → G} {c : Nat} (inj : Long d) (w : Window d f c) :
    slots d f=c := by
  obtain ⟨h,q,a,b⟩ := w
  obtain ⟨le,x,y,eq⟩ := b 255 (by decide)
  unfold slots
  rcases a with a|a
  · rw [if_neg]
    · omega
    intro eight
    exact inj _ _ (by omega : q 255<8) (by decide) (cancelR _ _ _ (eq.symm.trans eight))
  rw [if_pos (by rw [eq,show q 255=8 by omega])]
  omega

private theorem tally {c : Nat} (f : ∀ a∈l, slots d a.f=c) :
    ((l.map RowN.f).map (slots d)).sum=c*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun i m => f i (by simp [m]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,f a (by simp)]
    omega

private theorem indexed (v : Nat → Nat) (t : Nat) :
    ((List.range t).reverse.map v).sum=count t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ,List.reverse_append,List.map_append,sumCat,ih,count]
    simp [Nat.add_comm]

def Sloped (t K : Nat) (e : Code G) :=
  ∃ (d : G) (c : Nat → Nat), Generates d ∧ count t c+K=8*t ∧ ∀ i, i<t → Window d (e i) (c i)

theorem necessity {dec : G → Nat} (work : Register.Works t 255 D e dec)
    (many : 96≤t) (pos : 0<K) (space : 8*K<t) (size : (Group.elems (G:=G)).length+K=8*t+1)
    (exactD : D=14*t+12*K) : Sloped t K e := by
  obtain ⟨l,len,safe,valid,root,rad,labels⟩ := labeledWitness work
  obtain ⟨d,n,ws,lower,upper,span⟩ := lift safe (by omega)
  have := other l
  have inj : Long d := fun i j ij hj => injSpan safe span i j ij (by omega)
  obtain ⟨cap,bd⟩ := widths ws
  have gen : Generates d := spanCyclic safe span (by omega)
  rcases splitForce inj bd (by omega) valid root rad (by omega) (by omega) (by omega)
    with form|⟨u,g,b,p,low,high,rest,order⟩
  · omega
  have all (a) (m : a∈(u++g)++b) := bd a (p.mem_iff.mpr m)
  obtain ⟨rfl,lo,hi,slack,bill⟩ := pinnedSizes inj all low high rest order (valid_perm p valid)
    (by rw [←p.length_eq]; omega) (by rw [←p.length_eq,←totalPerm (width d) p]; omega)
  rw [List.append_nil] at p all
  have orderLen := p.length_eq
  rw [List.length_append] at orderLen
  have ok := valid_perm p valid
  have cost (a) (m : a∈u) := control inj all low high slack hi ok bill m
  have sub (a) (m : a∈u) := all a (List.mem_append_left _ m)
  obtain ⟨j,le,eq,vanish⟩ := reset (l:=u) (g:=g) (d:=d)
    (fun a m => shortBase (sub a m) (low a m) (cost a m))
    (fun a m => (decoded inj (all a (List.mem_append_right _ m)) (high a m).2).2.1.1)
  rw [←basesPerm p,root] at eq
  have zero : j=0 := by
    apply Nat.eq_zero_of_not_pos
    intro large
    apply generatesDistinct gen 0 j large (by omega)
    have h := opposite d j
    rw [←eq,rightZero] at h
    exact h.symm
  have left (a) (m : a∈u) := lowWindow inj (sub a m) (low a m) (cost a m) (vanish zero a m)
  have right (a) (m : a∈g) := highWindow inj all low high slack (by omega) hi ok bill m
  refine ⟨d,fun i => slots d (e i),gen,?_,?_⟩
  · have vals : ((l.map RowN.f).map (slots d)).sum=(((u++g).map RowN.f).map (slots d)).sum := by
      rw [List.map_map,List.map_map]
      exact totalPerm (slots d ∘ RowN.f) p
    rw [labels,List.map_append,List.map_append,sumCat,tally (l:=u) (c:=7)
      (fun a m => windowSlots inj (left a m)),tally (l:=g) (c:=8) (fun a m => windowSlots inj (right a m)),
      List.map_map,indexed] at vals
    change count t (slots d ∘ e)+K=8*t
    omega
  intro i fit
  have mem : e i∈l.map RowN.f := by
    rw [labels]
    exact List.mem_map.mpr ⟨i,List.mem_reverse.mpr (List.mem_range.mpr fit),rfl⟩
  obtain ⟨a,m,f⟩ := List.mem_map.mp mem
  change Window d (e i) (slots d (e i))
  rw [←f]
  rcases List.mem_append.mp (p.mem_iff.mp m) with m|m
  · have w := left a m
    rwa [windowSlots inj w]
  have w := right a m
  rwa [windowSlots inj w]

theorem sufficiency (size : (Group.elems (G:=G)).length+K=8*t+1)
    (exactD : D=14*t+12*K) (h : Sloped t K e) : ∃ dec, Register.Works t 255 D e dec := by
  obtain ⟨d,c,gen,bill,rows⟩ := h
  have all (i : Nat) : ∃ (h : Nat) (q : Nat → Nat), i<t →
      ∀ x, x≤255 → q x≤c i ∧ 29*q x≤x+h ∧ x+h+24*c i≤29*q x+220 ∧
        e i x=mul d (q x)+e i 0 := by
    by_cases hi : i<t
    · obtain ⟨h,q,_,p⟩ := rows i hi
      exact ⟨h,q,fun _ => p⟩
    exact ⟨0,fun _ => 0,fun z => (hi z).elim⟩
  let h := fun i => Classical.choose (all i)
  let f := fun i => Classical.choose (Classical.choose_spec (all i))
  have word (i : Nat) (hi : i<t) (x : Nat) (hx : x≤255) :
      f i x≤c i ∧ 29*f i x≤x+h i ∧ x+h i+24*c i≤29*f i x+220 ∧
      e i x=mul d (f i x)+e i 0 :=
    Classical.choose_spec (Classical.choose_spec (all i)) hi x hx
  let o := msg t e (fun _ => 0)
  let inv := fun x => Classical.choose (gen x)
  have invert (k : Nat) (lt : k < (Group.elems (G:=G)).length) :
      inv (delta (mul d k+o) o)=k := by
    have sub : delta (mul d k+o) o=mul d k := (delta_eq _ _ _).mpr rfl
    rw [sub]
    have spec : inv (mul d k) < (Group.elems (G:=G)).length ∧ mul d k=mul d (inv (mul d k)) :=
      Classical.choose_spec (gen (mul d k))
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big spec.1 spec.2)
    · exact Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big lt spec.2.symm)
  refine ⟨fun y => 29*inv (delta y o)+D-count t h,?_⟩
  intro x fit
  let q := fun i => f i (x i)
  have low : count t q < (Group.elems (G:=G)).length := by
    have := Counting.mono t q c (fun i hi => (word i hi _ (fit i hi)).1)
    omega
  have code : msg t e x=mul d (count t q)+o :=
    phaseSum t e d x q (fun i hi => (word i hi _ (fit i hi)).2.2.2)
  have lower := Counting.mono t (fun i => 29*q i) (fun i => x i+h i)
    (fun i hi => (word i hi _ (fit i hi)).2.1)
  have upper := Counting.mono t (fun i => x i+h i+24*c i) (fun i => 29*q i+220)
    (fun i hi => (word i hi _ (fit i hi)).2.2.1)
  rw [Counting.scale,Counting.add] at lower
  rw [Counting.add,Counting.add,Counting.scale,Counting.add,Counting.scale,Counting.const] at upper
  dsimp only
  rw [code,invert _ low]
  omega

theorem slopeClassification (many : 96≤t) (pos : 0<K) (space : 8*K<t)
    (size : (Group.elems (G:=G)).length+K=8*t+1) :
    (∃ dec, Register.Works t 255 (14*t+12*K) e dec) ↔ Sloped t K e := by
  constructor
  · rintro ⟨dec,w⟩
    exact necessity w many pos space size rfl
  exact sufficiency size rfl

theorem eleven (size : (Group.elems (G:=G)).length=2048) :
    (∃ dec, Register.Works 256 255 3596 e dec) ↔ Sloped 256 1 e :=
  slopeClassification (t:=256) (K:=1) (by decide) (by decide) (by decide) (by omega)

#print axioms necessity
#print axioms sufficiency
#print axioms slopeClassification
#print axioms eleven
end Slope.Grid
