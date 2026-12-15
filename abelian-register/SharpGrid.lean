import SharpWalk
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

namespace Walk
variable (s : Walk A L) (t : Walk B J)
def atPoint (p : Nat × Nat) := s.p p.1 + t.p p.2

theorem cmp (ok : apart A B) {i j k u : Nat} (ik : i≤k) (ju : j≤u)
    (h : k≤L) (g : u≤J) (eq : s.p i+t.p j=s.p k+t.p u) : i=k ∧ j=u := by
  by_cases a : i=k
  · rw [a,add_comm,add_comm (s.p k)] at eq
    exact ⟨a,t.index _ (by omega) g eq⟩
  by_cases b : j=u
  · rw [b] at eq
    exact ⟨s.index _ (by omega) h eq,b⟩
  obtain ⟨x,hx,ne,ex⟩ := s.step i k (by omega) h
  obtain ⟨y,hy,_,ey⟩ := t.step j u (by omega) g
  apply False.elim
  apply ne
  apply (ok x y hx hy ?_).1
  apply cancelR _ _ (s.p i+t.p j)
  rw [zero_add,add_assoc x y,←add_assoc y,add_comm y (s.p i),add_assoc (s.p i),←add_assoc x,←ex,←ey,eq]

theorem cross {i j k u : Nat} (eq : s.p i+t.p j=s.p k+t.p u) :
    delta (s.p i) (s.p k)=delta (t.p u) (t.p j) := by
  rw [delta_eq]
  apply cancelR _ _ (t.p j)
  rw [eq,add_comm (delta _ _),add_assoc,delta_spec]

theorem gridBound (az : A 0) (bz : B 0) (f : Nat → Nat × Nat) (N : Nat)
    (box : ∀ i, i<N → (f i).1≤L ∧ (f i).2≤J)
    (inj : ∀ i j, i<j → j<N → s.atPoint t (f i)≠s.atPoint t (f j)) :
    N≤card (plus A B) := by
  apply Nat.le_trans (imageLower (fun i => s.atPoint t (f i)) N inj)
  apply mono
  rintro _ ⟨i,h,rfl⟩
  obtain ⟨u,v⟩ := box i h
  refine ⟨_,_,?_,?_,rfl⟩
  · rcases Nat.eq_zero_or_pos (f i).1 with g|g
    · rwa [g,s.start]
    exact (s.belongs g u).1
  rcases Nat.eq_zero_or_pos (f i).2 with g|g
  · rwa [g,t.start]
  exact (t.belongs g v).1

private def arms (L j i : Nat) : Nat × Nat :=
  if i≤j then (0,i) else if i≤j+L then (i-j,j)
  else if i≤j+2*L+1 then (i-j-L-1,j+1) else (L,i-2*L)

private theorem armsBox (hj : j<J) (hi : i<2*L+J+1) :
    (arms L j i).1≤L ∧ (arms L j i).2≤J := by
  unfold arms; (repeat' split) <;> omega

private theorem armsOrder (h : i<k) :
    ((arms L j i).1≤(arms L j k).1 ∧ (arms L j i).2≤(arms L j k).2 ∧
     ((arms L j i).1≠(arms L j k).1 ∨ (arms L j i).2≠(arms L j k).2)) ∨
    ((arms L j k).1<(arms L j i).1 ∧ (arms L j i).2=j ∧ (arms L j k).2=j+1) := by
  unfold arms; (repeat' split) <;> omega

include s in
/-- A missing adjacent difference permits two complete parallel slices. -/
theorem armsLower (az : A 0) (bz : B 0) (ok : apart A B) (hj : j<J)
    (missing : ¬A (delta (t.p (j+1)) (t.p j))) : 2*L+J+1≤card (plus A B) := by
  apply s.gridBound t az bz (arms L j) _ (fun _ => armsBox hj)
  intro i k h g eq
  obtain ⟨u,v⟩ := armsBox (L:=L) (i:=i) hj (by omega)
  obtain ⟨w,z⟩ := armsBox hj g
  unfold atPoint at eq
  rcases armsOrder (L:=L) (j:=j) h with ⟨a,b,c⟩|⟨a,b,c⟩
  · have pair := s.cmp t ok a b w z eq
    exact c.elim (· pair.1) (· pair.2)
  obtain ⟨x,hx,_,e⟩ := s.step _ _ a u
  have diff := s.cross t eq
  rw [b,c,(delta_eq _ _ _).mpr e] at diff
  exact missing (diff ▸ hx)

end Walk


namespace Walk
private def bands (L J i : Nat) : Nat × Nat :=
  if i≤L then (i,0) else if i≤2*L+1 then (i-L-1,1)
  else if i≤2*L+J then (L-1,i-2*L) else (L,i-2*L-J+1)

private theorem bandsBox (g : 1≤J) (h : i<2*(L+J)) :
    (bands L J i).1≤L ∧ (bands L J i).2≤J := by
  unfold bands; (repeat' split) <;> omega

set_option maxHeartbeats 500000 in
private theorem bandsOrder (f : 1≤L) (h : i<k) :
    ((bands L J i).1≤(bands L J k).1 ∧ (bands L J i).2≤(bands L J k).2 ∧
     ((bands L J i).1≠(bands L J k).1 ∨ (bands L J i).2≠(bands L J k).2)) ∨
    ((bands L J k).1<(bands L J i).1 ∧ (bands L J i).2<(bands L J k).2 ∧
     ((bands L J i).1=(bands L J k).1+1 ∨ (bands L J k).2=(bands L J i).2+1)) ∨
    ((bands L J i).1+1=(bands L J k).1 ∧ (bands L J k).2<(bands L J i).2) := by
  unfold bands; (repeat' split) <;> omega

variable (s : Walk A L) (t : Walk B J)

private theorem separate (no : ∀ i, i<L → ¬ B (delta (s.p (i+1)) (s.p i)))
    {u : Nat} (g : i<L) (f : j<u) (h : u≤J) :
    s.p (i+1)+t.p j≠s.p i+t.p u := by
  intro eq
  obtain ⟨x,hx,_,e⟩ := t.step j u f h
  have d := s.cross t eq
  rw [(delta_eq _ _ _).mpr e] at d
  exact no i g (d.symm ▸ hx)

/-- Two initial rows and two final columns of the grid. -/
theorem strips (az : A 0) (bz : B 0) (ok : apart A B) (f : 1≤L) (g : 1≤J)
    (left : ∀ i, i<L → ¬ B (delta (s.p (i+1)) (s.p i)))
    (right : ∀ i, i<J → ¬ A (delta (t.p (i+1)) (t.p i))) :
    2*(L+J)≤card (plus A B) := by
  apply s.gridBound t az bz (bands L J) _ (fun _ => bandsBox g)
  intro i k h z eq
  obtain ⟨u,v⟩ := bandsBox (L:=L) (i:=i) g (by omega)
  obtain ⟨w,y⟩ := bandsBox g z
  unfold atPoint at eq
  rcases bandsOrder (J:=J) f h with ⟨a,b,c⟩|⟨a,b,c|c⟩|⟨a,b⟩
  · have pair := s.cmp t ok a b w y eq
    exact c.elim (· pair.1) (· pair.2)
  · rw [c] at eq
    exact s.separate t left (by omega) b y eq
  · rw [c,add_comm,add_comm (s.p (bands L J k).1)] at eq
    exact t.separate s right (by omega) a u eq.symm
  rw [←a] at eq
  exact s.separate t left (by omega) b v eq.symm
end Walk

#print axioms Walk.armsLower
#print axioms Walk.strips

end WordSum
