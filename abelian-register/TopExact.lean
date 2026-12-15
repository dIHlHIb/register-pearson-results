import TopBand
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


open Counting RegisterLower
variable {e : Code G} {dec : G → Nat}

def HalfTable (d : G) (f : Nat → G) (k : Nat) :=
  ∃ q : Nat → Nat, (∀ x, x≤255 → q x≤8 ∧ f x=mul d (q x)+f 0) ∧
    ∀ x y, x≤255 → y≤255 → 2*x+57*q y≤2*y+57*q x+56+k

def TopCode (n : Nat) (e : Code G) :=
  ∃ d, Generates d ∧ ((∀ i, i<n → Window d (e i) 8) ∨
    ∃ k : Nat → Nat, count n k≤1 ∧ ∀ i, i<n → HalfTable d (e i) (k i))

theorem topNecessary (w : Register.Works n 255 (14*n) e dec)
    (many : 96≤n) (size : (Group.elems (G:=G)).length=8*n+1) : TopCode n e := by
  obtain ⟨l,len,safe,valid,root,rad,labels⟩ := labeledWitness w
  obtain ⟨d,k,ws,lower,upper,span⟩ := lift safe (by omega)
  have := other l
  have inj : Long d := fun i j ij hj => injSpan safe span i j ij (by omega)
  obtain ⟨cap,bd⟩ := widths ws
  have gen : Generates d := spanCyclic safe span (by omega)
  have ready : Ready d l := ⟨inj,by omega,by rwa [len],
    topRows inj bd (by omega) valid root rad (by omega) (by omega)⟩
  have row (i) (hi : i<n) : ∃ a∈l, a.f=e i := by
    have mem : e i∈l.map RowN.f := by
      rw [labels]
      exact List.mem_map.mpr ⟨i,List.mem_reverse.mpr (List.mem_range.mpr hi),rfl⟩
    exact List.mem_map.mp mem
  refine ⟨d,gen,?_⟩
  by_cases all : Uniform d l
  · left
    intro i hi
    obtain ⟨a,m,u⟩ := row i hi
    rw [←u]; exact all a m
  right
  refine ⟨fun i => loss d (e i),?_,?_⟩
  · have eq := congrArg (fun r => (r.map (loss d)).sum) labels
    simp only [List.map_map,indexed] at eq
    change total (fun a => loss d a.f) l=count n (fun i => loss d (e i)) at eq
    rw [←eq]; exact ready.limited all
  intro i hi
  obtain ⟨a,m,u⟩ := row i hi
  change HalfTable d (e i) (loss d (e i))
  rw [←u]
  obtain ⟨f,g⟩ := (ready.rows _ m).label inj
  have atMost (x) (h : x≤255) := Nat.le_trans (g.fill.2.1 x h) (Nat.le_of_eq g.last)
  refine ⟨f,fun x h => ⟨atMost _ h,g.atVal _ h⟩,?_⟩
  intro x y hx hy
  have := ready.band all m x y _ _ hx hy (atMost x hx) (atMost y hy) (g.atVal _ hx) (g.atVal _ hy)
  omega

theorem decodeCollision {N : Nat} (h : Collision n N D e) :
    ∃ dec, Register.Works n N D e dec := by
  let F (z : G) (i : Nat) := ∃ x, RegisterLower.Fits n N x ∧ msg n e x=z ∧ count n x=i
  have best (z) : ∃ k, ∀ x, RegisterLower.Fits n N x → msg n e x=z →
      count n x≤k+2*D ∧ k≤count n x := by
    by_cases g : ∃ i, F z i
    · obtain ⟨i,p⟩ := g
      obtain ⟨k,⟨y,hy,ey,rfl⟩,le⟩ := least (F z) i p
      exact ⟨_,fun x hx ex => ⟨h x y hx hy (ex.trans ey.symm),le _ ⟨x,hx,ex,rfl⟩⟩⟩
    exact ⟨0,fun x hx ex => (g ⟨_,x,hx,ex,rfl⟩).elim⟩
  refine ⟨fun z => (best z).choose+D,?_⟩
  intro x hx
  have := (best _).choose_spec x hx rfl
  dsimp only; omega

theorem halfSufficient {k : Nat → Nat} (size : (Group.elems (G:=G)).length=8*n+1)
    (gen : Generates d) (totalLoss : count n k≤1)
    (rows : ∀ i, i<n → HalfTable d (e i) (k i)) :
    ∃ dec, Register.Works n 255 (14*n) e dec := by
  have words (i) : ∃ q : Nat → Nat, i<n →
      (∀ x, x≤255 → q x≤8 ∧ e i x=mul d (q x)+e i 0) ∧
      ∀ x y, x≤255 → y≤255 → 2*x+57*q y≤2*y+57*q x+56+k i := by
    by_cases hi : i<n
    · obtain ⟨q,a⟩ := rows i hi
      exact ⟨q,fun _ => a⟩
    exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  let label (x : Inputs) (i : Nat) := (words i).choose (x i)
  have read (x : Inputs) (h : RegisterLower.Fits n 255 x) :
      count n (label x)<(Group.elems (G:=G)).length ∧
      msg n e x=mul d (count n (label x))+msg n e (fun _ => 0) := by
    have bound := Counting.mono n (label x) (fun _ => 8)
      (fun i hi => ((words i).choose_spec hi).1 _ (h _ hi) |>.1)
    rw [Counting.const,Nat.mul_comm] at bound
    exact ⟨by omega,phaseSum _ _ _ _ _ (fun i hi => (((words i).choose_spec hi).1 _ (h _ hi)).2)⟩
  apply decodeCollision
  intro x y hx hy eq
  obtain ⟨u,a⟩ := read x hx
  obtain ⟨v,b⟩ := read y hy
  rw [a,b] at eq
  have same := cancelR _ _ _ eq
  have equal : count n (label x)=count n (label y) := Nat.le_antisymm
    (Nat.le_of_not_gt (fun z => generatesDistinct gen _ _ z u same.symm))
    (Nat.le_of_not_gt (fun z => generatesDistinct gen _ _ z v same))
  have bounds := Counting.mono n (fun i => 2*x i+57*label y i)
    (fun i => 2*y i+57*label x i+56+k i)
    (fun i hi => ((words i).choose_spec hi).2 _ _ (hx i hi) (hy i hi))
  simp only [Counting.add,Counting.scale,Counting.const] at bounds
  omega

/-- Complete classification at the right endpoint of the byte frontier. -/
theorem topClassification (many : 96≤n) (size : (Group.elems (G:=G)).length=8*n+1) :
    (∃ dec, Register.Works n 255 (14*n) e dec) ↔ TopCode n e := by
  constructor
  · rintro ⟨_,w⟩; exact topNecessary w many size
  rintro ⟨d,g,h|⟨k,lim,w⟩⟩
  · exact sufficiency (K:=0) (by omega) rfl
      ⟨d,fun _ => 8,g,by rw [Counting.const]; omega,h⟩
  exact halfSufficient size g lim w

theorem topByte (size : (Group.elems (G:=G)).length=2049) :
    (∃ dec, Register.Works 256 255 3584 e dec) ↔ TopCode 256 e :=
  topClassification (by decide) (by omega)

#print axioms topNecessary
#print axioms halfSufficient
#print axioms topClassification
#print axioms topByte

end Slope.Grid
