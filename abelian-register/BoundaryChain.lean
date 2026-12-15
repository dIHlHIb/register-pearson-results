import BoundaryDescent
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

/-- If a prefix outside the stabilizer has a predecessor under subtraction
of d, it occurs strictly earlier. Reversing the order would yield -d. -/
theorem earlier (low : card a.set=a.n+1) (neg : ¬a.set (-d))
    (pre : ∀ y, a.set y → ¬period a.set y → a.set (y+ -d))
    (b : i≤a.n) (o : ¬period a.set (a.p i)) :
    ∃ j, j<i ∧ a.p j=a.p i+ -d := by
  have t := imageExhaust a.p (a.n+1) a.set
    (fun i j ij jn => a.distinct i j ij (by omega))
    (fun i h => pref a (by omega)) (by omega)
  obtain ⟨j,h,e⟩ := t _ (pre _ (pref _ b) o)
  refine ⟨j,?_,e.symm⟩
  rcases Nat.lt_trichotomy j i with lt|z|gt
  · exact lt
  · subst j
    exact (neg (.inl (cancel _ _ _ (e.trans (rightZero _).symm)))).elim
  exact (neg (.inr ⟨_,_,gt,by omega,e.symm.trans (add_comm _ _)⟩)).elim

theorem chain (low : card a.set=a.n+1) (neg : ¬a.set (-d))
    (pre : ∀ y, a.set y → ¬period a.set y → a.set (y+ -d)) :
    ∃ k, a.set=plus (period a.set) (ray d k) := by
  obtain ⟨k,_,sub,b⟩ := rayEnd (base a) neg
  have inRay (i) (hi : i≤a.n) : plus (period a.set) (ray d k) (a.p i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases c : period a.set (a.p i)
      · exact subLeft _ (origin _ _) _ c
      obtain ⟨j,h,t⟩ := earlier low neg pre hi c
      obtain ⟨z,_,hz,⟨u,hu,rfl⟩,e⟩ := ih j h (by omega)
      have v : mul d (u+1)+z=a.p i := by
        rw [mulRight,add_comm,←add_assoc,e,t,shiftFwd]
      have s : u<k := by
        apply Nat.lt_of_le_of_ne hu
        intro g
        subst u
        exact b ((hz _).mpr (v.symm ▸ pref _ hi))
      exact ⟨_,_,hz,⟨u+1,s,rfl⟩,(add_comm _ _).trans v⟩
  refine ⟨k,?_⟩
  funext y; apply propext; constructor
  · intro h
    obtain ⟨i,u,rfl⟩ := imageExhaust a.p (a.n+1) a.set
      (fun i j ij jn => a.distinct i j ij (by omega))
      (fun i h => pref a (by omega)) (by omega) _ h
    exact inRay _ (by omega)
  rintro ⟨u,v,h,g,rfl⟩
  rw [add_comm]
  exact (h _).mp (sub _ g)

theorem firstOutside (h : ¬Sub a.set) (low : card a.set=a.n+1) :
    ∃ i, i≤a.n ∧ ¬period a.set (a.p i) ∧ ∀ j, j<i → period a.set (a.p j) := by
  obtain ⟨y,v,no⟩ : ∃ y, a.set y ∧ ¬period a.set y := by
    apply Classical.byContradiction
    intro no
    have e : a.set=period a.set := by
      funext z; apply propext
      exact ⟨fun q => Classical.byContradiction (fun t => no ⟨_,q,t⟩),
        fun p => by simpa only [zero_add] using (p 0).mp (base a)⟩
    exact h (e.symm ▸ perSub _)
  obtain ⟨i,u,rfl⟩ := imageExhaust a.p (a.n+1) a.set
    (fun i j ij jn => a.distinct i j ij (by omega))
    (fun i h => pref a (by omega)) (by omega) _ v
  obtain ⟨k,l,b,t⟩ := firstHit (fun j => ¬period a.set (a.p j)) no
  exact ⟨k,by omega,b,fun j h => Classical.byContradiction (fun n => (Nat.not_le_of_lt h) (t j n))⟩

/-- The exact minimum for a lone word is a progression of entire cosets,
including the subgroup case (one coset). -/
theorem lone (low : card a.set=a.n+1) :
    ∃ d k, a.set=plus (period a.set) (ray d k) := by
  by_cases h : Sub a.set
  · refine ⟨0,0,?_⟩
    funext y; apply propext
    constructor
    · intro u
      exact subLeft _ (origin _ _) _ (invariant (fun _ v => h.add v u))
    rintro ⟨z,_,hz,⟨i,g,rfl⟩,rfl⟩
    rw [show i=0 by omega,show mul (0:G) 0=0 from rfl,rightZero]
    simpa only [zero_add] using (hz 0).mp (base _)
  obtain ⟨i,_,no,first⟩ := firstOutside h low
  have pred (y) (v : a.set y) (out : ¬period a.set y) : a.set (y+ -a.p i) := by
    obtain ⟨j,u,rfl⟩ := imageExhaust a.p (a.n+1) a.set
      (fun i j ij jn => a.distinct i j ij (by omega))
      (fun i h => pref a (by omega)) (by omega) _ v
    rcases Nat.lt_trichotomy j i with lt|z|gt
    · exact (out (first _ lt)).elim
    · subst j; rw [rn]; exact base _
    exact .inr ⟨_,_,gt,by omega,(delta_spec _ _).symm⟩
  have neg : ¬a.set (-a.p i) := by
    intro b
    apply no
    have per : period a.set (-a.p i) := by
      apply invariant
      intro y v
      by_cases p : period a.set y
      · rw [add_comm]; exact (p _).mp b
      exact pred _ v p
    simpa only [doubleNeg] using (perSub _).neg per
  exact ⟨_,chain low neg pred⟩
#print axioms lone


theorem blockCount (s : Sub P) (neg : ¬plus P (ray d k) (-d)) :
    card (plus P (ray d k))=(k+1)*card P := by
  induction k with
  | zero =>
    have eq : plus P (ray d 0)=P := by
      funext z; apply propext
      refine ⟨?_,subLeft _ (origin _ _) _⟩
      rintro ⟨u,_,h,⟨i,b,rfl⟩,rfl⟩
      rwa [show i=0 by omega,show mul d 0=0 from rfl,rightZero]
    rw [eq,Nat.one_mul]
  | succ k ih =>
    let T := plus P (ray d k)
    have no : ¬T (-d) := by
      rintro ⟨u,_,h,⟨i,b,rfl⟩,e⟩
      exact neg ⟨_,_,h,⟨i,by omega,rfl⟩,e⟩
    have eq : plus P (ray d (k+1))=(fun y => P y ∨ T (-d+y)) := by
      funext z; apply propext; constructor
      · rintro ⟨u,_,h,⟨i,b,rfl⟩,rfl⟩
        cases i with
        | zero => left; rwa [show mul d 0=0 from rfl,rightZero]
        | succ i =>
          exact .inr ⟨_,_,h,⟨i,by omega,rfl⟩,by
            rw [mulRight d i,←add_assoc u,add_comm _ d,←add_assoc,neg_add,zero_add]⟩
      rintro (h|⟨u,_,h,⟨i,b,rfl⟩,e⟩)
      · exact subLeft _ (origin _ _) _ h
      exact ⟨_,_,h,⟨i+1,by omega,rfl⟩,by rw [mulRight,←add_assoc,e,add_comm _ d,←add_assoc,rn,zero_add]⟩
    have dis (y) (h : P y) (v : T (-d+y)) : False := by
      obtain ⟨u,z,p,b,e⟩ := v
      exact no ⟨_,_,s.add p (s.neg h),b,by rw [add_assoc,add_comm _ z,←add_assoc,e,shiftBack]⟩
    rw [eq,disjointSize dis,translateCard]
    change card P+card (plus P (ray d k))=_
    rw [ih no,Nat.succ_mul (k+1),Nat.add_comm]

theorem copiesMod (s : Sub P) (h : ∀ y∈p, P (y+ -d)) :
    plus P (sums p)=plus P (ray d p.length) := by
  induction p with
  | nil => rw [show sums ([] : List G)=ray d 0 from copies d 0]; rfl
  | cons x p ih =>
    have v (x d : G) (b : P (x+ -d)) (z) (g : plus P (ray x 1) z) : plus P (ray d 1) z := by
      obtain ⟨u,y,t,w,rfl⟩ := g
      rcases eitherStep w with rfl|rfl
      · exact ⟨_,_,t,origin _ _,rfl⟩
      exact ⟨_,_,s.add t b,single _,by rw [add_assoc,shiftFwd]⟩
    have t := h x (by simp)
    have u : plus P (ray x 1)=plus P (ray d 1) := by
      funext z; apply propext
      exact ⟨v _ _ t z,v _ _ (by simpa only [negSwap,doubleNeg] using s.neg t) z⟩
    rw [sums,←assoc,u,assoc,plusSwap (ray d 1),←assoc,ih (fun v h' => h v (by simp [h'])),
      assoc,plusRay,List.length_cons]
#print axioms blockCount

end Single
end Mixed
end WordSum
