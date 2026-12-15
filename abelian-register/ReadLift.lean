import ReadScale
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

theorem shiftZero (p : Small (f::t) K) : Small t (K+f.m 0) := by
  intro x y z w b c a d l u
  have g := p _ _ _ _ _ _ (Run.cons 0 (by decide) a) (Run.cons 0 (by decide) d)
    (by omega) (by omega)
  rwa [Int.add_assoc K,Int.add_assoc K]

theorem adjust (p : Small (f::t) K) (h : Run t x z b) (a : Run t y w c)
    (i : Nat) (hi : i≤255) :
    (K+(f.m i+z))%1024-(K+(f.m 0+z))%1024 =
    (K+(f.m i+w))%1024-(K+(f.m 0+w))%1024 := by
  apply wrapUnique
    (p _ _ _ _ _ _ (Run.cons i hi h) (Run.cons 0 (by decide) h) (by omega) (by omega))
    (p _ _ _ _ _ _ (Run.cons i hi a) (Run.cons 0 (by decide) a) (by omega) (by omega))
    (t:=f.m i-f.m 0)
  all_goals rw [←Int.sub_emod];congr 1;omega

theorem lift (p : Small s K) :
    ∃ t C, t.length=s.length ∧
      ∀ x z b, Run t x z b → ∃ w, Run s x w b ∧ C+z=(K+w)%1024 := by
  induction s generalizing K with
  | nil =>
    refine ⟨[],K%1024,rfl,?_⟩
    intro x z b a
    cases a
    exact ⟨0,.nil,by omega⟩
  | cons f t ih =>
    obtain ⟨l,C,n,m⟩ := ih (shiftZero p)
    obtain ⟨u,v,a⟩ := uniform t 0 (by decide)
    let g : Row := ⟨fun i => (K+(f.m i+u))%1024-(K+(f.m 0+u))%1024,f.bit⟩
    refine ⟨g::l,C,by simp [n],?_⟩
    intro x z b r
    cases r with
    | cons i hi h =>
      obtain ⟨w,q,j⟩ := m _ _ _ h
      have := adjust p a q i hi
      refine ⟨_,Run.cons i hi q,?_⟩
      dsimp only [g];rw [Int.add_assoc K] at j;omega

def Narrow (s : List Row) :=
  ∀ x y z w b c, Run s x z b → Run s y w c → z-w≤1023

def Tight (s : List Row) (U : Int) :=
  ∀ x y z w b, Run s x z b → Run s y w b → x-U*z-(y-U*w)≤13052

theorem reduce (ok : Works s U V D) (pos : 0≤U) (n : s.length=256)
    (small : D≤6526) :
    ∃ t, t.length=256 ∧ Narrow t ∧ Tight t U ∧ (U=51 ∨ U=52) := by
  obtain ⟨t,C,l,r⟩ := lift (smallStep ok pos n small)
  obtain ⟨k,a,h⟩ := uniform s 0 (by decide)
  have v := rawRange ok pos n small h
  refine ⟨t,by omega,?_,?_,by omega⟩
  · intro x y z w b c i j
    obtain ⟨_,_,e⟩ := r _ _ _ i
    obtain ⟨_,_,d⟩ := r _ _ _ j
    omega
  intro x y z w b i j
  obtain ⟨m,rr,e⟩ := r _ _ _ i
  obtain ⟨l,q,d⟩ := r _ _ _ j
  have := ok _ _ _ rr
  have := ok _ _ _ q
  rcases show U=51 ∨ U=52 by omega with h|h <;> subst U <;> omega
#print axioms lift
#print axioms reduce

end RegisterLimit.Readout
