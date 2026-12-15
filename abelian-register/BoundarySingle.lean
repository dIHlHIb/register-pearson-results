import BoundaryChain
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

theorem Limit.progression (h : Limit p a) (two : card (period (joint p [a]))=2)
    (hx : x∈p) :
    let P := period (joint p [a])
    ∃ k, a.n=2*k+1 ∧ a.set=plus P (ray x k) ∧
      (∀ y∈p, P (y+ -x)) ∧ joint p [a]=plus P (ray x (k+p.length)) := by
  intro P
  obtain ⟨low,eq⟩ := h.baseTwo two
  have oneLetter (y) (hy : y∈p) :
      ¬a.set (-y) ∧ ∀ v, a.set v → ¬period a.set v → a.set (v+ -y) := by
    obtain ⟨u,v⟩ := h.one two hy
    exact u.pred (by rw [v,two])
  obtain ⟨neg,pred⟩ := oneLetter x hx
  obtain ⟨k,b⟩ := chain low neg pred
  have r : a.set=plus P (ray x k) := by rw [eq] at b; exact b
  have s : Sub P := perSub _
  have cnt := blockCount (P:=P) (k:=k) (d:=x) s (by rwa [←r])
  rw [←r,low,show card P=2 from two] at cnt
  have nsub : ¬Sub a.set := by
    intro u
    have sub (y) (v : a.set y) : period a.set y := invariant (fun _ t => u.add t v)
    have t := mono sub
    rw [low,eq,two] at t
    have := a.long
    omega
  obtain ⟨i,hi,out,initial⟩ := firstOutside nsub low
  have cross (y) (hy : y∈p) : P (a.p i+ -y) := by
    obtain ⟨v,w⟩ := oneLetter y hy
    obtain ⟨j,hj,e⟩ := earlier low v w hi out
    rw [←e]; unfold P; rw [←eq]; exact initial _ hj
  have same (y) (hy : y∈p) : P (y+ -x) := meet s (cross x hx) (cross y hy)
  refine ⟨k,by omega,r,same,?_⟩
  rw [joint,WordSum.one,r,assoc,plusSwap (ray x k),←assoc,copiesMod s same,
    assoc,plusRay,Nat.add_comm p.length]

/-- The full mixed one-row alternative. In both nonsubgroup cases the
long length is odd. The branches exchange the sizes of the two factors
of the sumset cardinality. -/
theorem classifySingle (g : Good p [a]) (pos : 1≤p.length)
    (sm : card (joint p [a])<price p [a]) (bad : ¬Lift p [a])
    (no : ¬Sub (joint p [a])) :
    let P := period (joint p [a])
    ∃ k, a.n=2*k+1 ∧
      ((card P=k+1+p.length ∧ (∃ d, P d ∧ ∀ y∈p, y=d) ∧
         ∃ x, ¬P x ∧ ∀ y, joint p [a] y ↔ P y ∨ coset P x y) ∨
       (card P=2 ∧ ∃ x∈p, a.set=plus P (ray x k) ∧
         (∀ y∈p, P (y+ -x)) ∧ joint p [a]=plus P (ray x (k+p.length)))) := by
  intro P
  obtain ⟨x,hx⟩ : ∃ x, x∈p := by
    cases p with
    | nil => simp at pos
    | cons x p => exact ⟨x,by simp⟩
  have cnt := (obstruction g (by omega) bad).1
  rw [price,costCons,costNil] at cnt
  have q : Limit p a := ⟨g,by omega,bad⟩
  rcases q.branch with h|⟨_,_,_,_,_,two⟩
  · obtain ⟨v,r,w⟩ := twoCosets g (q.inside h) sm pos no
    obtain ⟨d,u⟩ := equalLetters g.1 v
    change card (joint p [a])=2*card P at r
    exact ⟨a.n/2,by omega,.inl ⟨by omega,⟨d,by rw [←u x hx]; exact h _ hx,u⟩,w⟩⟩
  obtain ⟨k,e,u,v,w⟩ := q.progression two hx
  exact ⟨k,e,.inr ⟨two,x,hx,u,v,w⟩⟩

#print axioms classifySingle

end Single
end Mixed
end WordSum
