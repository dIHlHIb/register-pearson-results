import SharpAtom
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

theorem entrance (A : G → Prop) (d : G) :
    card (fun x => A x ∧ ¬A (x+d))=card (fun x => A (x+d) ∧ ¬A x) := by
  let T (x : G) := A (x+d)
  have eq : card T=card A := by
    rw [←translateCard d A]
    apply congrArg card
    exact funext fun x => by unfold T; rw [add_comm]
  have p := pieces A T
  have q := pieces T A
  have i : (fun x => T x ∧ A x)=(fun x => A x ∧ T x) :=
    funext fun _ => propext and_comm
  rw [i] at q
  change card (fun x => A x ∧ ¬T x)=card (fun x => T x ∧ ¬A x)
  omega

def Exit (X B : G → Prop) (v : G) :=
  vacant X B v ∧ ∀ x, punct X x ↔ extra X B (v+ -x)

theorem Exit.out (h : Exit X B v) (bz : B 0) (g : punct X x) : ¬vacant X B (v+ -x) := by
  have p := (h.2 _).mp g
  exact fun no => no ⟨p.1,fun eq => p.2 (eq.symm ▸ bz)⟩

theorem vacZero : vacant X B 0 := fun h => h.2 rfl

theorem blocked (h : Atom X B) (p : punct X x) : ¬vacant X B x :=
  fun v => v ⟨subLeft X h.crit.2.1 _ p.1,p.2⟩

theorem findExit (h : Atom X B) : ∃ v, Exit X B v := by
  obtain ⟨x,p⟩ : ∃ x, punct X x := h.big
  apply Classical.byContradiction
  intro no
  have closed (z) (hz : vacant X B z) : vacant X B (z+ -x) := by
    rcases dichotomy h hz with a|b
    · exact a x p
    exact (no ⟨_,hz,b⟩).elim
  exact blocked h p ((invariant closed x).mpr (by rw [rn]; exact vacZero))

theorem Exit.move (a : Exit X B v) (b : Exit X B w) :
    period (punct X) (v+ -w) := by
  apply invariant
  intro x hx
  rw [a.2]
  have e : v+ -(x+(v+ -w))=w+ -x := by
    rw [negSwap,←add_assoc,reflect]
  rw [e]
  exact (b.2 _).mp hx

theorem Exit.extraFull (a : Exit X B v) (h : extra X B x) (s : period (punct X) y) :
    extra X B (x+y) := by
  have t : punct X (v+ -x) := (a.2 _).mpr (by rw [reflect]; exact h)
  have r := (a.2 _).mp (((perSub _).neg s _).mp t)
  rwa [negSwap,doubleNeg,add_comm y,←add_assoc,reflect] at r

theorem propagate (a : Atom X B) (g : vacant X B v) (p : punct X x)
    (b : vacant X B (v+ -x)) : ∀ y, punct X y → vacant X B (v+ -y) := by
  rcases dichotomy a g with c|c
  · exact c
  exact ((Exit.out ⟨g,c⟩ a.crit.2.1 p) b).elim

/-- The boundary of the union of occupied cosets fits in one coset.
The opposite boundary contains the entire identity coset. -/
theorem predecessor (a : Atom X B) (p : punct X x) (g : vacant X B v)
    (out : ¬period (punct X) v) :
    ∃ y, period (punct X) y ∧ vacant X B (v+x+y) := by
  let H := period (punct X)
  let W (z : G) := ∃ y, H y ∧ vacant X B (z+y)
  obtain ⟨f,t⟩ := findExit a
  have low (z) (hz : H z) : W z ∧ ¬W (z+x) := by
    refine ⟨⟨-z,(perSub _).neg hz,by rw [rn]; exact vacZero⟩,?_⟩
    rintro ⟨y,hy,b⟩
    rw [add_comm z,add_assoc] at b
    exact blocked a ((((perSub _).add hz hy) _).mp p) b
  have high : card (fun z => W (z+x) ∧ ¬W z)≤card H := by
    apply ontoSize (fun w => f+ -x+w)
    rintro z ⟨⟨y,hy,q⟩,bad⟩
    have e : Exit X B (z+x+y) := by
      rcases dichotomy a q with r|r
      · exact (bad ⟨y,hy,by
          have k := r _ p
          rwa [add_comm (z+x),add_assoc,shiftBack,add_comm] at k⟩).elim
      exact ⟨q,r⟩
    have w : H (z+x+y+ -f) := e.move t
    have r := (perSub _).add w ((perSub _).neg hy)
    refine ⟨_,r,?_⟩
    have eq : z+x+y+ -f+ -y=z+x+ -f := by
      rw [add_assoc (z+x+y),add_comm (-f),←add_assoc,shiftBack]
    rw [eq,add_comm (f+ -x),add_assoc _ (-f),←add_assoc (-f),neg_add,zero_add,shiftBack]
  have u : W v := ⟨0,(perSub _).zero,by rwa [rightZero]⟩
  apply Classical.byContradiction
  intro no
  rw [←entrance W x] at high
  exact out (exhaust low high v ⟨u,no⟩)


theorem vacFull (a : Atom X B) : OutFull (vacant X B) (period (punct X)) := by
  intro v hv out y hy
  obtain ⟨x,p⟩ : ∃ x, punct X x := a.big
  obtain ⟨s,u,r⟩ := predecessor a p hv out
  have z : v+x+s+ -(x+s)=v := by rw [add_assoc v x,shiftBack]
  have t := propagate a r ((u _).mp p) (by rwa [z])
  have k := t (x+s+ -y) ((((perSub _).neg hy) _).mp ((u _).mp p))
  rwa [negSwap,doubleNeg,add_comm y,←add_assoc,z] at k

theorem atomFull (a : Atom X B) : OutFull B (period (punct X)) := by
  intro v hv out y hy
  have p : punct (plus X B) v :=
    ⟨subRight a.crit.1 _ _ hv,fun h => out (h.symm ▸ (perSub _).zero)⟩
  have w : punct (plus X B) (v+y) := by
    apply Classical.byContradiction
    intro no
    have q := vacFull a _ no (fun b => out (((perSub _).move hy).mp b)) _ ((perSub _).neg hy)
    rw [shiftBack] at q
    exact q p
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,e⟩ := findExit a
  have r := e.extraFull ⟨w.1,bad⟩ ((perSub _).neg hy)
  rw [shiftBack] at r
  exact r.2 hv

theorem noPeriod (p : punct X x) : ¬period (punct X) x := by
  intro h
  have t := (h 0).mpr (by rwa [zero_add])
  exact t.2 rfl

theorem atomSingle (a : Atom X B) (triv : ¬Big (period (punct X)))
    (f : Exit X B v) (nz : v≠0) (p : punct X x) : ∀ y, punct X y → y=x := by
  have zero (z) (h : period (punct X) z) : z=0 := Classical.byContradiction
    (fun ne => triv ⟨_,h,ne⟩)
  obtain ⟨s,u,g⟩ := predecessor a p f.1 (fun b => nz (zero _ b))
  rw [zero _ u,rightZero] at g
  intro y q
  have b := propagate a g p (by rw [shiftBack]; exact f.1) _ q
  have t : Exit X B (v+x+ -y) := by
    rcases dichotomy a b with r|r
    · have k := r _ p
      rw [add_assoc (v+x),add_comm (-y),←add_assoc,shiftBack] at k
      exact (f.out a.crit.2.1 q k).elim
    exact ⟨b,r⟩
  have e := zero _ (t.move f)
  have j := cancelR _ _ (-v) (e.trans (rn _).symm)
  apply cancel v
  exact (congrArg (fun z => z+y) j).symm.trans (shiftFwd _ _)

theorem atomZero (a : Atom X B) (triv : ¬Big (period (punct X)))
    (f : Exit X B 0) :
    (∀ y, spanOf (punct X) y → period (plus X B) y) ∧ OutFull B (spanOf (punct X)) := by
  have s (x) (p : punct X x) : period (plus X B) x := by
    apply invariant
    intro v hv
    apply Classical.byContradiction
    intro no
    have nz : v+x≠0 := fun e => no (e.symm ▸ subLeft _ a.crit.2.1 _ a.crit.1)
    have g : vacant X B (v+x) := fun b => no b.1
    rcases dichotomy a g with r|r
    · have t := r _ p
      rw [shiftBack] at t
      have z : v=0 := Classical.byContradiction (fun ne => t ⟨hv,ne⟩)
      rw [z,zero_add] at no; exact no (subLeft _ a.crit.2.1 _ p.1)
    have u := Exit.move ⟨g,r⟩ f
    have negZ : -(0:G)=0 := (rightZero _).symm.trans (neg_add _)
    rw [negZ,rightZero] at u
    exact triv ⟨_,u,nz⟩
  have sat (y) (hy : spanOf (punct X) y) := hy _ (perSub _) s
  refine ⟨sat,?_⟩
  intro v hv out y hy
  have b := (sat _ hy v).mp (subRight a.crit.1 B v hv)
  apply Classical.byContradiction
  intro no
  have q : punct X (0+ -(v+y)) := (f.2 _).mpr (by rw [reflect]; exact ⟨b,no⟩)
  rw [zero_add] at q
  have r := (spanSub _).neg (gen q)
  rw [doubleNeg] at r
  exact out (((spanSub _).move hy).mp r)

#print axioms atomFull
#print axioms atomSingle
#print axioms atomZero

end WordSum
