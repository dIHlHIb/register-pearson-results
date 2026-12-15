import WeightChain
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {S : G → Prop}
/-- On functions invariant under the second axis, the differences of
    a string of exact length m span all strings of length at most m. -/
theorem consume (ax : Panel g S) {A B : V G}
    (ia : Still S A) (ib : Still S B)
    (ea : powD g m A=nilV) (exactA : ∀ i, powD g i A=nilV → m≤i)
    (eb : powD g m B=nilV) {T : V G → V G} (lin : Lin T)
    (z : T A=nilV) : T B=nilV := by
  induction m generalizing A B with
  | zero => change B=nilV at eb; rw [eb,lin.base]
  | succ m ih =>
    have ah := ia.lin (powLin g m)
    have bh := ib.lin (powLin g m)
    have f : powD g m A 0=true := by
      cases v : powD g m A 0 with
      | true => rfl
      | false => have := exactA _ (vanish ax ea ah v);omega
    have sub (C : V G) (ic : Still S C) (c : powD g m C=nilV) : T C=nilV := by
      refine ih (A:=dr g A) ?_ ic ?_ ?_ c ?_
      · exact ia.lin (drLin _)
      · rw [←(drLin _).pow]; exact ea
      · intro i y
        rw [←(drLin _).pow] at y
        have := exactA (i+1) y;omega
      rw [lin.step,z,(drLin _).base]
    cases v : powD g m B 0 with
    | false => exact sub _ ib (vanish ax eb bh v)
    | true =>
      have e : powD g m B=powD g m A := by
        funext x;rw [stable ax eb bh,stable ax ea ah,v,f]
      have t := sub (plusV B A) (ib.plus ia)
        (by rw [(powLin _ _).add,e,cancelV])
      rwa [lin.add,z,vn] at t

/-- Rank of the translation orbit, with the horizontal derivative charged
    one and the vertical derivative charged separately. -/
theorem chainRank (ax : Panel g S) (hh : ∀ h, S h → Still S (dr h F))
    (lo : powD g j F=nilV) (hi : ∀ h, S h → powD g k (dr h F)=nilV)
    (chains : Chain (fun A => ∃ T, Lin T ∧ A=T F) n) :
    n≤max j (2*k) := by
  obtain ⟨a,f,least⟩ := RegisterLower.least (fun i => ∀ u, S u → powD g i (dr u F)=nilV) k hi
  have le := least k hi
  have pick : ∃ h, S h ∧ ∀ i, powD g i (dr h F)=nilV → a≤i := by
    by_cases pos : a=0
    · obtain ⟨_,h,q,_⟩ := ax 0
      exact ⟨h,q,fun _ _ => by omega⟩
    apply Classical.byContradiction
    intro no
    have z := least (a-1) (by
      intro u z
      by_cases ok : powD g (a-1) (dr u F)=nilV
      · exact ok
      exact False.elim (no ⟨u,z,fun i v => by
        by_cases y : a≤i
        · exact y
        exact False.elim (ok (kill v (by omega)))⟩))
    omega
  obtain ⟨h,sh,best⟩ := pick
  have e := f h sh
  let W (A : V G) := ∃ T, Lin T ∧ A=T F
  have close : Closed W := by
    rintro _ _ ⟨T,p,rfl⟩ ⟨U,q,rfl⟩; exact ⟨_,p.plus q,rfl⟩
  let b := max (j-a) a
  have u : n≤a+b := by
    refine countBits ax close (dr h) (drLin h) (by
      rintro _ ⟨T,t,rfl⟩;rw [←t.step];exact (hh _ sh).lin t) ?_
      (chains.incl ?_)
    · let Z (A : V G) := W A ∧ dr h A=nilV
      have cz : Closed Z := by
        rintro A B ⟨p,u⟩ ⟨q,v⟩
        exact ⟨close _ _ p q,by rw [(drLin _).add,u,v,cancelV]⟩
      intro l chain
      have c : Chain (fun A => Z A ∧ powD g b A=nilV) l := by
        apply chain.incl
        rintro _ ⟨⟨T,t,rfl⟩,inv⟩
        refine ⟨⟨⟨T,t,rfl⟩,inv⟩,?_⟩
        rw [←t.pow]
        apply consume ax (hh _ sh) _ e best _ t _
        · intro u v;rw [(drLin _).pow];exact kill (f u v) (by unfold b;omega)
        · rw [←power];exact kill lo (by unfold b;omega)
        rwa [t.step]
      have d := countBits (b:=0) ax cz (fun A => A) idLin (by
        rintro _ ⟨⟨T,t,rfl⟩,inv⟩ u v
        rw [←t.step]
        exact consume ax (hh _ sh) (hh _ v) e best (f _ v) t (by rwa [t.step])) (by
        rintro s ⟨A,y,p,q,_⟩
        by_cases z : 0<s
        · have eq : A 0=nilV := (p 0 z).2
          have v := q 0 z; rw [eq] at v;contradiction
        omega) c
      omega
    rintro _ ⟨T,t,rfl⟩
    exact ⟨⟨T,t,rfl⟩,by rw [←t.step,←t.pow,e,t.base]⟩
  unfold b at u;omega

theorem spacing (ax : Panel g S) (hh : ∀ h, S h → Still S (dr h F))
    (lo : powD g j F=nilV) (hi : ∀ h, S h → powD g k (dr h F)=nilV)
    (one : F 0=true) (e : Nat → G) (fit : max j (2*k)*r≤n) :
    ∃ x y, x≤n ∧ y+r≤x ∧ F (delta (e x) (e y))=true := by
  apply Classical.byContradiction
  intro no
  let d := max j (2*k)
  have c : Chain (fun A => ∃ T, Lin T ∧ A=T F) (d+1) := by
    refine ⟨fun i => tr (-(e (i*r))) F,fun l => e (l*r),fun i _ => ⟨_,trLin _,rfl⟩,?_,?_⟩
    · intro i _;simp only [tr,opposite,one]
    intro i l lt bound
    apply Bool.eq_false_iff.mpr
    intro eq
    apply no
    have t := Nat.mul_le_mul_right r lt
    rw [Nat.succ_mul] at t
    exact ⟨l*r,i*r,Nat.le_trans (Nat.mul_le_mul_right r (show l≤d by omega)) fit,t,eq⟩
  exact Nat.not_succ_le_self d (chainRank ax hh lo hi c)

theorem flagSpacing (ax : Axes g h) (hh : h+h=0)
    (lo : powD g j F=nilV) (hi : powD g k (dr h F)=nilV)
    (one : F 0=true) (e : Nat → G) (fit : max j (2*k)*r≤n) :
    ∃ x y, x≤n ∧ y+r≤x ∧ F (delta (e x) (e y))=true := by
  have panel : Panel g (fun u => u=h) := by
    intro y
    obtain ⟨i,v⟩ := ax y
    exact ⟨i,h,rfl,v⟩
  exact spacing panel (by rintro _ rfl _ rfl;exact twice hh _) lo (by rintro _ rfl;exact hi) one e fit

#print axioms chainRank
#print axioms spacing

end RegisterLimit.Weighted
