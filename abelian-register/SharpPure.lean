import SharpOffer
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

namespace Exact
variable {mode : Nat}
theorem transfer (r : Inc s t) (p : Priced t mode) : Priced s mode :=
  fun _ _ _ _ _ l q => p _ _ _ _ _ (r _ _ _ l) (r _ _ _ q)

theorem impossible128 (kind : mode=1 ∨ mode=2) (p : Priced s mode) (n : s.length=128) : False := by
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
    apply defeat kind (transfer inc p) h F _ act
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
  have lim := transfer inc p
  apply defeat kind lim (by omega) fee _ (.inl a)
  intro a b ha hb q
  have top := Run.cons (f:=g) a ha L
  rw [q] at top
  have := (lim _ _ _ _ _ top (.cons b hb R)).1;omega



theorem noStack (h : Better (s++t)) (n : s.length=128) (l : t.length=128)
    (a : Stack s false) : False := by
  obtain ⟨mode,k,p⟩ := pureLift h n a
  exact impossible128 k p (by simpa using l)
end Exact

#print axioms Exact.noStack
end RegisterLimit.Readout
