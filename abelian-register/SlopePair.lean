import SlopeCritical
namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

private theorem sumMul (d : G) (i j : Nat) : mul d (i+j)=mul d i+mul d j := by
  induction i with
  | zero => simp [mul,zero_add]
  | succ i ih => rw [Nat.succ_add,mul,mul,ih,add_assoc]

private theorem groupSet {a : RowN N G} (ha : Regular a) {d : G}
    (prog : ∀ i, i≤q a → sample a i=mul d i) (x : G) :
    B a x ↔ ∃ i, i≤q a ∧ x=mul d i := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := sampleCover ha hx
    exact ⟨i,hi,prog i hi⟩
  · rintro ⟨i,hi,rfl⟩
    rw [←prog i hi]
    exact sampleMem ha hi

private theorem coeffZero {a : RowN N G} (ha : Regular a) {d : G}
    (pa : ∀ i, i≤q a → sample a i=mul d i) (i : Nat) (hi : i≤q a) (zero : mul d i=0) :
    i=0 := by
  by_cases h : i=0
  · exact h
  · exact False.elim ((forward ha (show 0<i by omega) hi).2
      ((sampleZero a).trans ((pa i hi).trans zero).symm))

private theorem noPeriod {a b : RowN N G} (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {d : G} (pa : ∀ i, i≤q a → sample a i=mul d i)
    (pb : ∀ i, i≤q b → sample b i=mul d i) (k : Nat) (small : k≤q a+q b)
    (zero : mul d k=0) : k=0 := by
  let i := min k (q a)
  have hi : i≤q a := Nat.min_le_right _ _
  have hik : i≤k := Nat.min_le_left _ _
  have hj : k-i≤q b := by unfold i; omega
  have eq : mul d i+mul d (k-i)=0 := by rwa [←sumMul,Nat.add_sub_of_le hik]
  obtain ⟨x,y⟩ := ok _ _ ((groupSet ha pa _).mpr ⟨i,hi,rfl⟩)
    ((groupSet hb pb _).mpr ⟨k-i,hj,rfl⟩) eq
  have := coeffZero ha pa i hi x
  have := coeffZero hb pb (k-i) hj y
  omega

private theorem indices {a b : RowN N G} (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {d : G} (pa : ∀ i, i≤q a → sample a i=mul d i)
    (pb : ∀ i, i≤q b → sample b i=mul d i) (i j : Nat) (hi : i≤q a+q b)
    (hj : j≤q a+q b) (eq : mul d i=mul d j) : i=j := by
  have one {i j : Nat} (le : i≤j) (inside : j≤q a+q b) (h : mul d i=mul d j) : i=j := by
    have z : mul d (j-i)=0 := by
      apply RegisterLower.cancel (mul d i)
      rw [←sumMul,Nat.add_sub_of_le le,RegisterLower.rightZero,h]
    have := noPeriod ha hb ok pa pb _ (by omega) z
    omega
  rcases Nat.le_total i j with le|le
  · exact one le hj eq
  · exact (one le hi eq.symm).symm

private theorem sampleValue {a : RowN N G} {d : G} (pa : ∀ i, i≤q a → sample a i=mul d i)
    (i : Nat) (hi : i≤q a) : a.f (i*(a.r+1))=mul d i+a.f 0 := by
  rw [←pa i hi]
  exact (delta_spec _ _).symm

private theorem firstValue {a : RowN N G} (ha : Regular a) {d : G}
    (pa : ∀ i, i≤q a → sample a i=mul d i) : a.f (a.r+1)=d+a.f 0 := by
  have := sampleValue pa 1 (by have := qRange ha; omega)
  simpa [mul,RegisterLower.rightZero] using this

/-- In the first cell the observations at sample 2 and at the last sample
    restrict every intermediate value to one of the two endpoint levels. -/
private theorem twoLevels {a b : RowN N G} (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {d : G} (pa : ∀ i, i≤q a → sample a i=mul d i)
    (pb : ∀ i, i≤q b → sample b i=mul d i) (x : Nat) (hx : x<a.r+1) :
    a.f x=a.f 0 ∨ a.f x=d+a.f 0 := by
  have ar := qRange ha
  have br := qRange hb
  have bound (j : Nat) (lo : 2≤j) (hi : j≤q a) :
      ∃ k, k≤q a ∧ mul d j+a.f 0=mul d k+a.f x ∧ 0<k := by
    have gap := Nat.mul_le_mul_right (a.r+1) lo
    rw [Nat.two_mul] at gap
    have fit := sampleFit ha hi
    let z := delta (a.f (j*(a.r+1))) (a.f x)
    have mem : B a z := Or.inr ⟨j*(a.r+1),x,⟨fit,by omega,by rw [ha.1,zero_add]; exact (delta_spec _ _).symm⟩,by omega⟩
    obtain ⟨k,hk,eq⟩ := (groupSet ha pa z).mp mem
    have v := (delta_eq _ _ _).mp eq
    have positive : 0<k := by
      by_cases zero : k=0
      · rw [zero] at v
        change a.f (j*(a.r+1))=0+a.f x at v
        rw [zero_add] at v
        exact False.elim ((a.sep _ x fit (by omega)) v)
      · omega
    exact ⟨k,hk,(sampleValue pa j hi).symm.trans v,positive⟩
  obtain ⟨k,hk,eqk,pk⟩ := bound 2 (by decide) (by omega)
  -- Consecutive samples advance the coefficient by one. Each comparison
  -- stays in the injective range even when the two row lengths differ.
  have walk (j : Nat) (lo : 2≤j) (hi : j≤q a) :
      ∃ t, t≤q a ∧ t=k+(j-2) ∧ mul d j+a.f 0=mul d t+a.f x := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases start : j+1=2
      · rw [start]
        exact ⟨k,hk,by omega,eqk⟩
      · obtain ⟨t,ht,rank,val⟩ := ih (by omega) (by omega)
        obtain ⟨u,hu,vu,_⟩ := bound (j+1) lo hi
        have eq : mul d (t+1)=mul d u := by
          apply cancelR _ _ (a.f x)
          rw [mul,add_assoc,←val,←add_assoc]
          exact vu
        have same := indices ha hb ok pa pb _ _ (by omega) (by omega) eq
        exact ⟨u,hu,by omega,vu⟩
  obtain ⟨last,hl,same,_⟩ := walk (q a) (by omega) (Nat.le_refl _)
  by_cases two : k=2
  · rw [two] at eqk
    exact Or.inl (RegisterLower.cancel _ _ _ eqk).symm
  · have one : k=1 := by omega
    rw [one] at eqk
    have f : mul d 2=mul d 1+d := by simp [mul,RegisterLower.rightZero]
    rw [f,add_assoc] at eqk
    exact Or.inr (RegisterLower.cancel _ _ _ eqk).symm

private theorem straighten {a b : RowN N G} (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {d : G} (pa : ∀ i, i≤q a → sample a i=mul d i)
    (pb : ∀ i, i≤q b → sample b i=mul d i) : Straight a d := by
  have first := firstValue ha pa
  refine ⟨groupSet ha pa,?_,first⟩
  obtain ⟨k,hk,least⟩ := RegisterLower.least (fun j => a.f j=d+a.f 0) (a.r+1) first
  have small := least _ first
  have pos : 0<k := by
    by_cases zero : k=0
    · rw [zero] at hk
      have zd : d=0 := cancelR _ _ (a.f 0) (hk.symm.trans (zero_add _).symm)
      have one := coeffZero ha pa 1 (by have := qRange ha; omega) (by simp [mul,zd,zero_add])
      omega
    · omega
  have prev : a.f (k-1)=a.f 0 := by
    rcases twoLevels ha hb ok pa pb (k-1) (by omega) with h|h
    · exact h
    · have := least _ h; omega
  have fit : a.r+1≤N := by simpa using sampleFit ha (j:=1) (by have := qRange ha; omega)
  refine ⟨k-1,k,⟨by omega,by omega,?_⟩,by omega⟩
  rw [ha.1,zero_add,hk,prev,←add_assoc,neg_add,zero_add]

theorem regularPair {a b : RowN N G} (ha : Regular a) (hb : Regular b) (hs : Safe [a,b])
    (hp : Pair a b) : ∃ d, Straight a d ∧ Straight b d := by
  have ok := compatibleOfSafe hs
  obtain ⟨d,pa,pb⟩ := sharedProgression ha hb ok hp
  exact ⟨d,straighten ha hb ok pa pb,straighten hb ha (compatibleSwap ok) pb pa⟩

theorem pairStraight {a b : Row G} (ha : Tight a) (hb : Tight b) (hs : Safe [a,b])
    (hp : Pair a b) : ∃ d, Straight a d ∧ Straight b d :=
  regularPair (tightRegular ha) (tightRegular hb) hs hp

#print axioms regularPair
#print axioms localPrice
#print axioms tightTypes
#print axioms pairStraight
end Slope
