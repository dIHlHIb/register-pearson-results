import HalfCost
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

theorem Inc.transfer (r : Inc s t) (p : Bound t) : Bound s :=
  fun _ _ _ _ _ l q => p _ _ _ _ _ (r _ _ _ l) (r _ _ _ q)

theorem impossible128 (p : Bound s) (n : s.length=128) : False := by
  obtain ⟨x,y,z,w,b,c,l,r,m⟩ := maxWidth s
  by_cases same : b=c
  · subst c
    have limit := (p _ _ _ _ _ l r).1
    have pick : ∃ f t, t.length=127 ∧ Inc (f::t) s ∧ (Active f ∨ ∀ g∈t, ¬Active g) := by
      by_cases v : ∃ g∈s, Active g
      · obtain ⟨g,o,a⟩ := v
        obtain ⟨t,u,q⟩ := reroute o
        exact ⟨g,t,by omega,q,.inl a⟩
      cases s with
      | nil => simp at n
      | cons f s =>
        rw [List.length_cons] at n
        exact ⟨f,s,by omega,fun _ _ _ h => h,.inr (fun g h a => v ⟨g,by simp [h],a⟩)⟩
    obtain ⟨f,t,h,inc,act⟩ := pick
    obtain ⟨X,Y,Z,W,B,C,L,R,F⟩ := maxWidth t
    apply defeat (inc.transfer p) h F _ act
    intro i j u v _
    have := m _ _ _ _ _ _ (inc _ _ _ (.cons i u L)) (inc _ _ _ (.cons j v R));omega
  have l' : Run (s.map id) x z b := by simpa using l
  have r' : Run (s.map id) y w c := by simpa using r
  obtain ⟨g,t,i,j,X,Y,Z,W,B,h,inc,u,v,d,L,R,k1,k2,k3,k4⟩ := pull id l' r' same
  simp only [List.map_id,id_eq] at d L R k3 k4
  have a : Active g := by
    by_cases eq : g.bit i=g.bit 0
    · exact ⟨j,v,by rw [eq] at d;exact Ne.symm d⟩
    exact ⟨i,u,eq⟩
  have fee : Cap t (Z-W) := by
    intro x' y' z' w' b' c' l'' r''
    have := m _ _ _ _ _ _ (inc _ _ _ (.cons i u l'')) (inc _ _ _ (.cons j v r''));omega
  have lim := inc.transfer p
  apply defeat lim (by omega) fee _ (.inl a)
  intro a b ha hb q
  have top := Run.cons (f:=g) a ha L
  rw [q] at top
  have := (lim _ _ _ _ _ top (.cons b hb R)).1;omega

theorem coveredLower {dec : Decoder} (n : s.length=128) (cover : Cover t 128)
    (ok : Fits (s++t) dec D) : 6527≤D := by
  by_cases small : D≤6526
  · exact False.elim (impossible128 (lifted (bulkSafe cover ok small)) (by simpa using n))
  omega

theorem pinLower {dec : Decoder} (n : s.length=128) (m : t.length=127)
    (p : ∀ g∈t, Ends g) (q : Five f) (ok : Fits (s++(t++[f])) dec D) : 6527≤D := by
  have h := pinCover p q
  rw [m] at h
  exact coveredLower n h ok

theorem canonicalPins : ∀ g∈List.replicate 127 short, Ends g := by
  intro g h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  exact ⟨shortFive 0 (by decide) (by decide),shortFive 4 (by decide) (by decide)⟩

theorem halfLower {dec : Decoder} (n : s.length=128) (ok : Fits (s++Tail128) dec D) :
    6527≤D := by
  exact pinLower n (List.length_replicate (n:=127) (a:=short)) canonicalPins shortFive ok

theorem halfExact (D : Nat) :
    (∃ (s : List Row) (dec : Decoder), s.length=128 ∧ Fits (s++Tail128) dec D) ↔ 6527≤D := by
  constructor
  · rintro ⟨s,d,n,p⟩;exact halfLower n p
  intro h
  refine ⟨first::full::List.replicate 126 short,fun z b => 51*z+bias b,by simp,?_⟩
  intro x z b p
  have r : Run scheme x z b := p
  have := sharp x z b r;dsimp only;omega
theorem sparseExact (D : Nat) :
    (∃ (s t : List Row) (f : Row) (dec : Decoder), s.length=128 ∧ t.length=127 ∧
      (∀ g∈t, Ends g) ∧ Five f ∧ Fits (s++(t++[f])) dec D) ↔ 6527≤D := by
  constructor
  · rintro ⟨s,t,f,d,n,m,p,q,h⟩;exact pinLower n m p q h
  intro h
  obtain ⟨s,d,n,q⟩ := (halfExact D).mpr h
  exact ⟨s,List.replicate 127 short,short,d,n,by simp,canonicalPins,shortFive,q⟩
#print axioms coveredLower
#print axioms sparseExact
#print axioms impossible128
#print axioms halfLower
#print axioms halfExact
end RegisterLimit.Readout
