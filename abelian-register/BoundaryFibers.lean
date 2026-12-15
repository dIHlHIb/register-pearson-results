import BoundaryClass
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}
namespace Single
variable {P H T : G → Prop}

def coset (P : G → Prop) (x y : G) := P (y+ -x)

theorem baseCoset (P : G → Prop) : coset P 0=P := by
  funext x
  have : - (0:G)=0 := by simpa only [rightZero] using neg_add (0:G)
  rw [coset,this,rightZero]

theorem meet (s : Sub P) (h : coset P x z) (t : coset P y z) : coset P x y := by
  have v := s.add (s.neg t) h
  rwa [negSwap,doubleNeg,←add_assoc,shiftFwd] at v

theorem cosetSize (P : G → Prop) (x : G) : card (coset P x)=card P := by
  rw [show coset P x=(fun y => P (-x+y)) from funext fun y => by rw [coset,add_comm]]
  exact translateCard _ _

theorem disjointSize (h : ∀ z, A z → B z → False) :
    card (fun z => A z ∨ B z)=card A+card B := by
  have b : card (fun z => A z ∧ B z)≤0 := shortCover _ [] (by
    rintro z ⟨p,q⟩; exact (h z p q).elim)
  have := inclExcl A B
  omega

def prefixes (a : Row G) := Slope.imageN a.p (a.n+1)
def holes (p : List G) (a : Row G) (z : G) := joint p [a] z ∧ ¬prefixes a z

theorem holeCount (sm : card (joint p [a])<price p [a]) :
    card (holes p a)≤2*p.length := by
  have u := imageLower a.p (a.n+1) (fun i j h g => a.distinct i j h (by omega))
  have b : ∀ z, prefixes a z → joint p [a] z := by
    rintro _ ⟨i,h,rfl⟩
    rw [cons]; exact subLeft _ (first _ _) _ (pref _ (by omega))
  have := minusSize b
  rw [price,costCons,costNil] at sm
  change _≤card (prefixes a) at u
  unfold holes
  omega

theorem freeFloor (h : valid p) : p.length+1≤card (sums p) := by
  have g : Good p [] := ⟨h,trivial,nilApart _⟩
  simpa only [massNil,zeroRow,Nat.zero_add] using g.floor

/-- Each occupied coset has at least |F|-1 missing prefixes. Translate
the negatives of nonzero free sums by the earliest prefix in that coset. -/
theorem fiberHoles (g : Good p [a]) (sp : ∀ y, sums p y → period (joint p [a]) y)
    (hx : joint p [a] x) :
    ∃ T : G → Prop, card T+1=card (sums p) ∧
      ∀ z, T z → holes p a z ∧ coset (period (joint p [a])) x z := by
  let P := period (joint p [a])
  have s := perSub (joint p [a])
  let seen (i) := i≤a.n ∧ coset P x (a.p i)
  have firstPoint : ∃ v, joint p [a] v ∧ coset P x v ∧
      ∀ j, j≤a.n → coset P x (a.p j) → ∃ i, i≤j ∧ v=a.p i := by
    by_cases b : ∃ i, seen i
    · obtain ⟨i,h⟩ := b
      obtain ⟨k,_,⟨t,r⟩,w⟩ := firstHit _ h
      exact ⟨a.p k,by rw [cons]; exact subLeft _ (first _ _) _ (pref _ t),r,
        fun j h q => ⟨k,w j ⟨h,q⟩,rfl⟩⟩
    exact ⟨x,hx,by rw [coset,rn]; exact s.zero,fun j h t => (b ⟨j,h,t⟩).elim⟩
  obtain ⟨v,hv,cv,early⟩ := firstPoint
  let E (z : G) := sums p (v+ -z)
  let T (z : G) := E z ∧ z≠v
  have ev : E v := by unfold E; rw [rn]; exact bottom _
  have eq : card T+1=card (sums p) := by
    have r : card E=card (sums p) := shiftReflect _ _
    have u := pieces E (fun z => z=v)
    have b : card (fun z => E z ∧ z=v)=1 :=
      Nat.le_antisymm (shortCover _ [v] (fun _ h => List.mem_singleton.mpr h.2))
        (by
          have pos := inc (A:=fun _ : G => False) (B:=fun z => E z ∧ z=v)
            (fun _ h => h.elim) (fun h => h) ⟨ev,rfl⟩
          omega)
    change _+card T=card E at u
    omega
  refine ⟨T,eq,?_⟩
  rintro z ⟨hz,ne⟩
  have t := s.neg (sp _ hz)
  rw [negSwap,doubleNeg] at t
  have c : coset P x z := by
    have w := s.add t cv
    rwa [←add_assoc,shiftFwd] at w
  refine ⟨⟨by simpa only [add_comm v (z+ -v),shiftFwd] using (t v).mp hv,?_⟩,c⟩
  rintro ⟨j,h,rfl⟩
  obtain ⟨i,ij,rfl⟩ := early j (by omega) c
  have u : i<j := Nat.lt_of_le_of_ne ij (fun e => ne (by rw [e]))
  have w := (goodCons.mp g).2
  rw [zeroRow] at w
  have st := (rowWalk a).step i j u (by omega)
  obtain ⟨b,hb,nz,tb⟩ := st
  apply nz
  apply (w b _ hb hz ?_).1
  rw [←add_assoc,←show a.p j=b+a.p i from tb,rn]

#print axioms fiberHoles


theorem twoCosets (g : Good p [a]) (sp : ∀ y, sums p y → period (joint p [a]) y)
    (sm : card (joint p [a])<price p [a]) (pos : 1≤p.length)
    (no : ¬Sub (joint p [a])) :
    let P := period (joint p [a])
    card (sums p)=p.length+1 ∧ card (joint p [a])=2*card P ∧
    ∃ x, ¬P x ∧ ∀ y, joint p [a] y ↔ P y ∨ coset P x y := by
  intro P
  have s : Sub P := perSub _
  have sub (y) (h : P y) : joint p [a] y := by
    simpa only [zero_add] using (h 0).mp (first _ _)
  obtain ⟨x,hx,nx⟩ : ∃ x, joint p [a] x ∧ ¬P x := by
    apply Classical.byContradiction
    intro b
    have e : P=joint p [a] := funext fun v => propext
      ⟨sub _,fun h => Classical.byContradiction fun t => b ⟨_,h,t⟩⟩
    exact no (e ▸ s)
  obtain ⟨D,u,r⟩ := fiberHoles g sp (first _ _)
  rw [baseCoset] at r
  obtain ⟨E,v,t⟩ := fiberHoles g sp hx
  have dis (y) (b : P y) (c : coset P x y) : False :=
    nx (by simpa only [doubleNeg] using s.neg ((s.move (x:= -x) b).mp
      (by rw [add_comm]; exact c)))
  have c := disjointSize (A:=D) (B:=E) (fun y h q => dis y (r y h).2 (t y q).2)
  have subset : ∀ z, D z ∨ E z → holes p a z :=
    fun z h => h.elim (fun b => (r _ b).1) (fun b => (t _ b).1)
  have lo := freeFloor g.1
  have hi := holeCount sm
  have b := mono subset
  have eq : joint p [a]=(fun y => P y ∨ coset P x y) := by
    funext y; apply propext
    constructor
    · intro hy
      obtain ⟨T,w,h⟩ := fiberHoles g sp hy
      obtain ⟨z,hz⟩ : ∃ z, T z := by
        apply Classical.byContradiction
        intro e
        have r : card T≤0 := shortCover _ [] (fun z a => (e ⟨z,a⟩).elim)
        omega
      obtain ⟨q,m⟩ := h _ hz
      rcases exhaust subset (by omega) _ q with k|k
      · left
        rw [←baseCoset P]
        exact meet s (by rw [baseCoset]; exact (r _ k).2) m
      exact .inr (meet s (t _ k).2 m)
    rintro (h|h)
    · exact sub _ h
    have a := (h x).mp hx
    rwa [add_comm x,shiftFwd] at a
  exact ⟨by omega,by rw [eq,disjointSize dis,cosetSize]; omega,x,nx,
    fun y => Iff.of_eq (congrFun eq y)⟩

#print axioms twoCosets


theorem equalLetters (g : valid p) (sm : card (sums p)=p.length+1) :
    ∃ d, ∀ x∈p, x=d := by
  by_cases b : 2≤p.length
  · obtain ⟨d,n,w,f,e⟩ := lev g (by omega)
    rw [e,raySize f] at sm
    have t := Nat.succ.inj sm
    refine ⟨d,?_⟩
    clear g b sm e f
    induction w with
    | nil => simp
    | @cons k n p x pos h u ih =>
      have := u.size
      rw [List.length_cons] at t
      intro y hy
      rcases List.mem_cons.mp hy with rfl|a
      · rw [h,show k=1 by omega]; exact rightZero _
      exact ih (by omega) _ a
  cases p with
  | nil => exact ⟨0,by simp⟩
  | cons x p =>
    rw [List.length_cons] at b
    rw [show p=[] from List.length_eq_zero_iff.mp (by omega)]
    exact ⟨x,by simp⟩

theorem periodsInherited (v : period X d) : period (plus A X) d := by
  apply invariant
  rintro _ ⟨u,w,h,t,rfl⟩
  exact ⟨_,_,h,(v _).mp t,(add_assoc _ _ _).symm⟩

theorem largeStep (out : ¬period (joint (x::p) l) x) :
    card (joint p l)+card (period (joint (x::p) l))≤card (joint (x::p) l) := by
  let S := joint (x::p) l
  let P := period S
  have s := perSub S
  have sub (y) (h : joint p l y) : S y := by
    unfold S; rw [freeCons]; exact subRight (origin _ _) _ _ h
  have hole : ∃ y, S y ∧ ¬plus (joint p l) P y := by
    apply Classical.byContradiction
    intro no
    apply out
    apply invariant
    intro y hy
    have v : plus (joint p l) P y := Classical.byContradiction (fun u => no ⟨_,hy,u⟩)
    obtain ⟨t,z,ht,hz,rfl⟩ := v
    rw [add_assoc,add_comm z,←add_assoc]
    apply (hz _).mp
    unfold S; rw [freeCons]
    exact ⟨_,_,single _,ht,add_comm _ _⟩
  obtain ⟨y,hy,miss⟩ := hole
  have add : ∀ z, P (-y+z) → S z ∧ ¬joint p l z := by
    intro z hz
    refine ⟨?_,fun u => miss ⟨z,_,u,s.neg hz,?_⟩⟩
    · have t := (hz y).mp hy
      rwa [←add_assoc,rn,zero_add] at t
    rw [negSwap,doubleNeg,←add_assoc,rn,zero_add]
  have a := mono add
  rw [translateCard] at a
  have e := minusSize sub
  change _+card P≤card S
  omega

end Single
end Mixed
end WordSum
