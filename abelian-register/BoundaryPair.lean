import Boundary
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

variable {H : G → Prop}

/-- Structural conditions forced by a nonlinear example with at least two long words. -/
structure EdgeCase (p : List G) (l : List (Row G)) : Prop where
  ok : Good p l
  many : 2≤l.length
  tight : card (joint p l)+1=price p l
  bad : ¬Lift p l

theorem EdgeCase.perm (g : EdgeCase p l) (h : l.Perm r) : EdgeCase p r :=
  ⟨g.ok.perm h,h.length_eq ▸ g.many,by rw [←jointPerm p h,←pricePerm p h,g.tight],
   fun t => g.bad (t.perm h.symm)⟩

theorem EdgeCase.pair (g : EdgeCase p (a::l)) :
    Thin a ∧ card (joint p l)=price p l ∧ ¬Periodic (joint p l) ∧
    Critical (joint p l) a.set := by
  obtain ⟨h,t,s,b⟩ := g
  rw [List.length_cons] at t
  have no : ¬Directed a.set := fun v => b (directedLift h (by omega) (by omega) v)
  obtain ⟨r,w⟩ := goodCons.mp h
  rw [priceCons] at s
  have n := a.long
  have u := ceiling p l
  have fail : ¬Lift p l := fun q => by have := more h q b; omega
  have low : price p l≤card (joint p l)+1 := by
    have : ¬card (joint p l)+2≤price p l := fun e => fail (inverse r e)
    omega
  have np : ¬Periodic (joint p l) := fun q => by have := wind h q; omega
  have pay : price p l≤card (joint p l) :=
    Nat.le_of_not_gt fun q => fail (boundary r q np)
  have cnt := spend h
  have sz : card a.set=a.n+2 := by
    by_cases e : card a.set≤a.n+1
    · rcases minimal e with per|d
      · have v := periodicGrow r.walk (base _) (first _ _) w per
        have := rowSize a
        rw [←cons] at v; omega
      exact (no (forward d)).elim
    omega
  exact ⟨⟨sz,no⟩,by omega,np,first _ _,base _,w.symm,by rw [plusSwap,←cons]; omega⟩

theorem notIsolated (w : Walk X n) (z : X 0) (small : card X<2*n) : ¬Isolated X := by
  rintro ⟨d,nz,f,h,k⟩
  have := doubleWalk w d nz f h z (by
    intro i hi qi
    have v := w.belongs hi qi
    exact ⟨v.1,k _ v.1 v.2⟩)
  omega

/-- In a coset alternative of the critical-pair proof, the small side
meets H in exactly {0,d}. Any additional element of H besides 0,d,-d
would give two disjoint paths, even allowing one exceptional point. -/
theorem threeOnly (w : Walk X n) (small : card X<2*n)
    (s : Sub H) (cr : Critical X A) (full : OutFull A H)
    (den : Dense A H) (xd : X d) (hd : H d) (nz : d≠0) :
    ∀ z, H z → z=0 ∨ z=d ∨ z= -d := by
  have miss : ¬A (-d) := fun h => nz (cr.2.2.1 _ _ xd h (rn _)).1
  have only (v) (h : H v) (q : X v) (p : v≠0) : v=d := by
    have e := den _ _ (s.neg h) (s.neg hd)
      (fun b => p (cr.2.2.1 _ _ q b (rn _)).1) miss
    rw [←doubleNeg v,e,doubleNeg]
  intro z hz
  by_cases a : z=0
  · exact .inl a
  by_cases b : z=d
  · exact .inr (.inl b)
  by_cases c : z= -d
  · exact .inr (.inr c)
  have out : ¬X z := fun h => b (only _ hz h a)
  have back : ¬X (-z) := fun h => c (by
    have e := only _ (s.neg hz) h (negNe a); rw [←e,doubleNeg])
  let V (x : G) := X x ∨ x=d+z
  have big := doubleWalk w z a out back (show V 0 from .inl cr.1) (by
    intro i h t
    obtain ⟨u,v⟩ := w.belongs h t
    refine ⟨.inl u,?_⟩
    by_cases k : H (w.p i)
    · exact .inr (by rw [only _ k u v])
    have az : A z := Classical.byContradiction (fun r => c (den _ _ hz (s.neg hd) r miss))
    exact .inl (absorb s cr full _ u k _ az hz))
  have one : card (fun x => x=d+z)≤1 :=
    shortCover _ [d+z] (fun _ h => List.mem_singleton.mpr h)
  have := inclExcl X (fun x => x=d+z)
  unfold V at big
  omega

#print axioms EdgeCase.pair
#print axioms threeOnly


theorem outsideOne (s : Sub H) (b : Big H) (sz : card a.set≤a.n+2)
    (f : OutFull a.set H) (hv : a.set x) (nx : ¬H x) (hd : H d) (nd : ¬a.set d) :
    ∀ y, a.set y → ¬H y → H (y+ -x) := by
  obtain ⟨u,hu,m⟩ := cosetWitness s b sz f hv nx
  intro y hy ny
  obtain ⟨v,hv,n⟩ := cosetWitness s b sz f hy ny
  have eq : u=v := cancel _ _ _ (missingUnique sz (m d hd nd) (n d hd nd))
  rw [←eq] at hv
  have r := s.add (s.neg hv) hu
  rwa [negSwap,doubleNeg,←add_assoc,shiftFwd] at r

theorem threeSize (s : Sub H) (h : H d) (nz : d≠0) (ne : d≠ -d) :
    3≤card H := by
  have t := inc (A:=fun y => y=0) (B:=fun y => y=0 ∨ y=d)
    (fun _ e => .inl e) nz (.inr rfl)
  have v := inc (B:=H) (A:=fun y => y=0 ∨ y=d)
    (by rintro _ (rfl|rfl); exact s.zero; exact h)
    (fun u => u.elim (negNe nz) (Ne.symm ne)) (s.neg h)
  have u := positive (A:=fun y : G => y=0) (show (0:G)=0 from rfl)
  omega

/-- A proper period group costs at least one missing coset. An additional
missing element is forced by compatibility inside the period group. -/
theorem periodGap (cr : Critical X A) (outside : ¬∀ y, A y → period (plus X A) y)
    (h : A d) (nz : d≠0) (p : period (plus X A) d) :
    card (period (plus X A))+2≤card A := by
  let S := plus X A
  let P := period S
  have s : Sub P := perSub _
  have zero : S 0 := subLeft _ cr.2.1 _ cr.1
  have sub : ∀ y, X y → S y := subLeft _ cr.2.1
  have hole : ∃ y, S y ∧ ¬plus X P y := by
    apply Classical.byContradiction
    intro no
    apply outside
    intro a ha
    apply invariant
    intro y hy
    have v : plus X P y := Classical.byContradiction (fun u => no ⟨_,hy,u⟩)
    obtain ⟨t,z,ht,hz,rfl⟩ := v
    rw [add_assoc,add_comm z,←add_assoc]
    exact (hz _).mp ⟨_,_,ht,ha,rfl⟩
  obtain ⟨y,hy,miss⟩ := hole
  let T (z) := P (-y+z)
  have eq : card T=card P := translateCard _ _
  have nt : ¬T (-d) := by
    intro g
    have r := s.add g p
    unfold T at g
    change P (-y+ -d+d) at r
    rw [shiftFwd] at r
    exact miss ⟨0,y,cr.1,by simpa only [doubleNeg] using s.neg r,zero_add _⟩
  have add : ∀ z, T z → S z ∧ ¬X z := by
    intro z hz
    refine ⟨?_,fun u => miss ⟨z,_,u,s.neg hz,?_⟩⟩
    · have t := (hz y).mp hy
      rwa [←add_assoc,rn,zero_add] at t
    rw [negSwap,doubleNeg,←add_assoc,rn,zero_add]
  have a := inc add nt ⟨by simpa only [zero_add] using ((s.neg p) _).mp zero,
    fun u => nz (cr.2.2.1 _ _ u h (neg_add _)).2⟩
  have e := minusSize sub
  have t := cr.2.2.2
  change card X+card A=card S+1 at t
  change card P+2≤_
  omega

#print axioms periodGap

end Mixed
end WordSum
