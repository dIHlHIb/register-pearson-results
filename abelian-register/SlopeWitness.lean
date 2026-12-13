import Slope

namespace Slope
open UniqueSum RegisterLower Counting
variable {N : Nat} {G : Type} [Group G]

local instance : Std.Associative (fun a b : G => a+b) := ⟨Group.add_assoc⟩
local instance : Std.Commutative (fun a b : G => a+b) := ⟨Group.add_comm⟩

private theorem pathPerm {l l' : List (RowN N G)} (p : l.Perm l') {g : G} {u v : Nat}
    (path : Path l g u v) : Path l' g u v := by
  induction p generalizing g u v with
  | nil => exact path
  | cons a p ih =>
    cases path with
    | cons h rest => exact Path.cons h (ih rest)
  | swap a b l =>
    cases path with
    | @cons _ _ _ db _ _ xb yb hb tail =>
      cases tail with
      | @cons _ _ g da u v xa ya ha rest =>
        have res := Path.cons ha (Path.cons hb rest)
        rwa [show da+(db+g)=db+(da+g) by ac_rfl,
          Nat.add_left_comm xa, Nat.add_left_comm ya] at res
  | trans h k ih ik => exact ik (ih path)

theorem valid_perm {l l' : List (RowN N G)} {D : Nat} (perm : l.Perm l') (h : Valid l D) :
    Valid l' D := fun u v path => h u v (pathPerm perm.symm path)

/-- Rows are listed in the same order as the recursive register sum. -/
private inductive Matches (e : Code G) : Nat → List (RowN N G) → Prop
  | nil : Matches e 0 []
  | last {a : RowN N G} {t : Nat} {l : List (RowN N G)}
      (same : a.f=e t) (rest : Matches e t l) : Matches e (t+1) (a::l)

def bases : List (RowN N G) → G
  | [] => 0
  | a::l => a.base+bases l

private theorem matchLength {e : Code G} {t : Nat} {l : List (RowN N G)}
    (h : Matches e t l) : l.length=t := by
  induction h with
  | nil => rfl
  | last _ _ ih => simp [ih]

private theorem initial (e : Code G) (t : Nat) :
    ∃ l : List (RowN N G), Matches e t l ∧ bases l=0 := by
  induction t with
  | zero => exact ⟨[],.nil,rfl⟩
  | succ t ih =>
    obtain ⟨l,hm,hb⟩ := ih
    obtain ⟨⟨x,y⟩,hy,hx,eq,best⟩ := maxGap N (e t)
    let a : RowN N G := {
      f := e t, r := x-y, base := 0, lo := y, hi := x
      fit := hx, len := by dsimp at hy; omega
      eq := by simpa only [Group.zero_add] using eq
      sep := by
        intro u v hu gap same
        have h := best u v hu (by omega) same
        dsimp at h
        omega
      strong := fun ne => False.elim (ne rfl)
      peak := by
        intro u v hu gap same
        rw [Group.zero_add] at same
        have h := best u v hu (by omega) same
        dsimp at h
        omega }
    exact ⟨a::l,.last rfl hm,by change 0+bases l=0; rw [Group.zero_add,hb]⟩

private theorem updateFit {t x : Nat} {u : Inputs} (h : Fits t N u) (hx : x≤N) :
    Fits (t+1) N (extend t x u) := by
  intro i hi
  by_cases eq : i=t
  · simp [extend,eq,hx]
  · simpa [extend,eq] using h i (by omega)

private theorem updateCount (t x : Nat) (u : Inputs) :
    count (t+1) (extend t x u) = x+count t u := by
  have pref (k : Nat) (le : k≤t) : count k (extend t x u)=count k u := by
    induction k with
    | zero => rfl
    | succ j ih => simp [count,ih (by omega),extend,show j≠t by omega]
  rw [count,pref t (by omega)]
  simp [extend,Nat.add_comm]

/-- Every path can be read back as two ordinary input vectors. -/
private theorem realize {e : Code G} {t : Nat} {l : List (RowN N G)} (hm : Matches e t l)
    {g : G} {u v : Nat} (path : Path l g u v) :
    ∃ x y, Fits t N x ∧ Fits t N y ∧ count t x=u ∧ count t y=v ∧
      msg t e x=g+(bases l+msg t e y) := by
  induction hm generalizing g u v with
  | nil =>
    cases path
    exact ⟨fun _ => 0,fun _ => 0,fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ hi => (Nat.not_lt_zero _ hi).elim,rfl,rfl,by simp [msg,accum,bases,Group.zero_add]⟩
  | @last a t l same _ ih =>
    cases path with
    | @cons _ _ g d u v x y step rest =>
      obtain ⟨X,Y,fx,fy,cx,cy,eq⟩ := ih rest
      obtain ⟨hx,hy,hxy⟩ := step
      rw [same] at hxy
      refine ⟨extend t x X,extend t y Y,updateFit fx hx,updateFit fy hy,
        by rw [updateCount,cx],by rw [updateCount,cy],?_⟩
      rw [extend_msg,extend_msg,bases,eq,hxy]
      ac_rfl

private theorem fromCollision {e : Code G} {t D : Nat} {l : List (RowN N G)}
    (c : Collision t N D e) (hm : Matches e t l) (hz : bases l=0) : Valid l D := by
  intro u v path
  obtain ⟨x,y,fx,fy,rfl,rfl,eq⟩ := realize hm path
  exact c x y fx fy (by simpa only [hz,Group.zero_add] using eq)

private theorem baseline (l : List (RowN N G)) : ∃ u v, Path l 0 u v ∧ u=v+total RowN.r l := by
  induction l with
  | nil => exact ⟨0,0,.nil,rfl⟩
  | cons a l ih =>
    obtain ⟨u,v,p,eq⟩ := ih
    have step : Step a 0 a.hi a.lo :=
      ⟨a.fit,by have := a.len; have := a.fit; omega,by simpa only [Group.zero_add] using a.eq⟩
    have next := Path.cons step p
    rw [Group.zero_add] at next
    refine ⟨_,_,next,?_⟩
    change a.hi+u = a.lo+v+(a.r+total RowN.r l)
    have := a.len
    omega

private theorem budgetR {D : Nat} {l : List (RowN N G)} (h : Valid l D) : total RowN.r l≤2*D := by
  obtain ⟨u,v,path,eq⟩ := baseline l
  have b := h u v path
  omega

/-- A strict step increases the baseline distance. This also makes the
    former strict local separation sufficient for both new separation laws. -/
private theorem bump (a : RowN N G) (d : G) (x y : Nat) (step : Step a d x y)
    (gain : y+a.r<x) : ∃ b : RowN N G, b.f=a.f ∧ b.base=d+a.base ∧ a.r<b.r := by
  let P := fun j => ∃ u v, Step a d u v ∧ v≤u ∧ j=N-(u-v)
  obtain ⟨j,⟨u,v,h,le,eq⟩,best⟩ := least P _ ⟨x,y,step,by omega,rfl⟩
  have opt := best _ ⟨x,y,step,by omega,rfl⟩
  have upper := h.1
  have xl := step.1
  have inc : a.r<u-v := by omega
  let b : RowN N G := {
    f := a.f, r := u-v, base := d+a.base, lo := v, hi := u
    fit := upper, len := by omega
    eq := by rw [Group.add_assoc]; exact h.2.2
    sep := fun s t hs bs => a.sep s t hs (by omega)
    strong := fun _ s t hs bs => a.sep s t hs (by omega)
    peak := by
      intro s t hs bs same
      have st : Step a d s t := ⟨hs,by omega,by simpa only [Group.add_assoc] using same⟩
      have op := best _ ⟨s,t,st,by omega,rfl⟩
      omega }
  exact ⟨b,rfl,rfl,inc⟩

private theorem improve {e : Code G} {l : List (RowN N G)} {g : G} {k : Nat}
    (tr : Trail l g k) {t : Nat} (hm : Matches e t l) :
    ∃ l' : List (RowN N G), Matches e t l' ∧ bases l'=g+bases l ∧ total RowN.r l+k≤total RowN.r l' := by
  induction tr generalizing t with
  | nil => exact ⟨[],hm,(Group.zero_add _).symm,Nat.le_refl _⟩
  | @skip a l g k _ ih =>
    cases hm with
    | last same rest =>
      obtain ⟨l',match',eq,b⟩ := ih rest
      refine ⟨a::l',.last same match',?_,?_⟩
      · change a.base+bases l'=g+(a.base+bases l)
        rw [eq]
        ac_rfl
      · change a.r+total RowN.r l+k≤a.r+total RowN.r l'
        omega
  | @take a l g d k mem ne _ ih =>
    cases hm with
    | last same rest =>
      obtain ⟨l',match',eq,b⟩ := ih rest
      obtain ⟨x,y,step,gain⟩ := mem.resolve_left ne
      obtain ⟨a',f',base',inc⟩ := bump a d x y step gain
      refine ⟨a'::l',.last (f'.trans same) match',?_,?_⟩
      · change a'.base+bases l'=(d+g)+(a.base+bases l)
        rw [eq,base']
        ac_rfl
      · change a.r+total RowN.r l+(k+1)≤a'.r+total RowN.r l'
        omega

private theorem labels {t : Nat} {e : Code G} {l : List (RowN N G)} (m : Matches e t l) :
    l.map RowN.f = (List.range t).reverse.map e := by
  induction m with
  | nil => rfl
  | last e' _ ih => simp [List.range_succ,e',ih]

theorem labeledWitness {t D : Nat} {e : Code G} {dec : G → Nat}
    (works : Register.Works t N D e dec) :
    ∃ l : List (RowN N G), l.length=t ∧ Safe l ∧ Valid l D ∧ bases l=0 ∧ total RowN.r l≤2*D ∧
      l.map RowN.f = (List.range t).reverse.map e := by
  have c := Register.collision works
  let P := fun j => ∃ l : List (RowN N G), Matches e t l ∧ bases l=0 ∧ j=2*D-total RowN.r l
  obtain ⟨l₀,hm₀,hz₀⟩ := initial (N:=N) e t
  obtain ⟨j,⟨l,hm,hz,loss⟩,best⟩ := least P _ ⟨l₀,hm₀,hz₀,rfl⟩
  have valid := fromCollision c hm hz
  refine ⟨l,matchLength hm,?_,valid,hz,budgetR valid,labels hm⟩
  intro k tr
  obtain ⟨l',hm',eq,gain⟩ := improve tr hm
  have zero : bases l'=0 := by simpa only [Group.zero_add,hz] using eq
  have b := budgetR (fromCollision c hm' zero)
  have opt := best _ ⟨l',hm',zero,rfl⟩
  omega

theorem rootedWitness {t D : Nat} {e : Code G} {dec : G → Nat}
    (works : Register.Works t N D e dec) :
    ∃ l : List (RowN N G), l.length=t ∧ Safe l ∧ Valid l D ∧ bases l=0 ∧ total RowN.r l≤2*D := by
  obtain ⟨l,size,h,v,z,b,_⟩ := labeledWitness works
  exact ⟨l,size,h,v,z,b⟩

theorem fixedWitness {t D : Nat} {e : Code G} {dec : G → Nat}
    (works : Register.Works t N D e dec) :
    ∃ l : List (RowN N G), l.length=t ∧ Safe l ∧ Valid l D ∧ total RowN.r l≤2*D := by
  obtain ⟨l,size,h,v,_,b⟩ := rootedWitness works
  exact ⟨l,size,h,v,b⟩

theorem witness {t D M : Nat} (ok : Register.Feasible t N D M) :
    ∃ (G : Type) (inst : UniqueSum.Group G), inst.elems.length=M ∧
    ∃ l : List (@RowN N G inst), l.length=t ∧ Safe l ∧ Valid l D ∧ total RowN.r l≤2*D := by
  obtain ⟨G,inst,size,e,dec,works⟩ := ok
  exact ⟨G,inst,size,fixedWitness works⟩

#print axioms labeledWitness
#print axioms rootedWitness
#print axioms fixedWitness
#print axioms witness
#print axioms valid_perm
end Slope
