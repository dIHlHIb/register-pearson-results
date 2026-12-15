import BoundarySingle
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

/-- A progression starting at zero in the quotient by the stabilizer. -/
def Blocks (A : G → Prop) := ∃ d k, A=plus (period A) (ray d k)

theorem completeBlocks (sub : ∀ y, A y → plus (period A) (ray d k) y)
    (inside : ∀ y, ray d k y → A y) : Blocks A := by
  refine ⟨d,k,?_⟩
  funext z; apply propext
  refine ⟨sub _,?_⟩
  rintro ⟨x,y,h,t,rfl⟩
  rw [add_comm]; exact (h y).mp (inside _ t)

theorem subgroupBlocks (s : Sub A) : Blocks A := by
  apply completeBlocks (d:=0) (k:=0)
  · intro y h
    exact subLeft _ (origin _ _) _ (invariant (fun _ t => s.add t h))
  rintro _ ⟨i,g,rfl⟩
  rw [show i=0 by omega]; exact s.zero

theorem pairBlocks (v : ∀ y, A y ↔ period A y ∨ coset (period A) x y) : Blocks A := by
  have s := perSub A
  apply completeBlocks (d:=x) (k:=1)
  · intro y h
    rcases (v _).mp h with p|p
    · exact subLeft _ (origin _ _) _ p
    exact ⟨_,_,p,single _,shiftFwd _ _⟩
  intro y h
  rcases eitherStep h with rfl|rfl
  · exact (v _).mpr (.inl s.zero)
  exact (v _).mpr (.inr (by rw [coset,rn]; exact s.zero))

theorem tripleBlocks (eq : A=plus a.set a.set) (t : Triangle a (period A) d x) :
    Blocks A := by
  have s := perSub A
  have ax : a.set x := (t.shape _).mpr (.inr (.inr (by rw [rn]; exact s.zero)))
  have inc (y) (v : a.set y) : plus (period A) (ray x 1) y := by
    rcases (t.shape y).mp v with rfl|rfl|h
    · exact subLeft _ (origin _ _) _ s.zero
    · exact subLeft _ (origin _ _) _ t.inside
    exact ⟨_,_,h,single _,shiftFwd _ _⟩
  apply completeBlocks (d:=x) (k:=2)
  · intro y h
    obtain ⟨u,v,p,q,rfl⟩ := (show plus a.set a.set y from eq ▸ h)
    obtain ⟨u1,u2,h1,h2,rfl⟩ := inc _ p
    obtain ⟨v1,v2,g1,g2,rfl⟩ := inc _ q
    exact ⟨_,u2+v2,s.add h1 g1,by
      rw [←show 1+1=2 by decide,←plusRay]
      exact ⟨_,_,h2,g2,rfl⟩,by
        rw [add_assoc,←add_assoc v1,add_comm v1 u2,add_assoc u2,add_assoc]⟩
  intro y h
  rw [←show 1+1=2 by decide,←plusRay] at h
  have m (v) (hv : ray x 1 v) : a.set v :=
    (eitherStep hv).elim (fun e => e ▸ base _) (fun e => e ▸ ax)
  rw [eq]
  obtain ⟨u,v,p,q,rfl⟩ := h
  exact ⟨_,_,m _ p,m _ q,rfl⟩

/-- One uniform statement for all length lists including the first
possible obstruction to a lift. -/
theorem blocks (g : Good p l) (sm : card (joint p l)<price p l) :
    Blocks (joint p l) := by
  by_cases yes : Lift p l
  · obtain ⟨d,n,m,_,_,_,e⟩ := yes
    exact completeBlocks (d:=d) (k:=m+n)
      (by rw [e]; exact subRight (perSub _).zero _) (by rw [e]; exact fun _ h => h)
  by_cases h : Sub (joint p l)
  · exact subgroupBlocks h
  cases l with
  | nil =>
    rw [price,costNil,zeroRow] at sm
    exact (yes (freeLift (lev g.1 (by omega)))).elim
  | cons a l =>
    cases l with
    | nil =>
      cases p with
      | nil =>
        rw [jointNil,WordSum.one] at sm ⊢
        rw [price,costCons,costNil,List.length_nil] at sm
        have := rowSize a
        exact lone (by omega)
      | cons x p =>
        obtain ⟨k,_,r⟩ := classifySingle g (by simp) sm yes h
        rcases r with ⟨_,_,x,_,v⟩|⟨_,x,_,_,_,e⟩
        · exact pairBlocks v
        exact ⟨_,_,e⟩
    | cons z l =>
      obtain ⟨rfl,_,u,v,d,x,e,_,_,same,t⟩ := (classify g (by simp) sm yes).resolve_left h
      exact tripleBlocks (by rw [jointPerm _ e,jointNil,pairSet,←same]) t

#print axioms blocks

end Single
end Mixed
end WordSum
