import Compression
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable {G : Nat → Nat}

noncomputable def grouped (n : Nat) (H G : Nat → Nat) (k : Nat) :=
  H (mark n H G k)

theorem markBound (g : Valid n G) (H : Nat → Nat) (l : k≤n) :
    mark n H G k≤n :=
  Nat.le_trans (markSpec g H l).1 (rightSpec H l).2.1

theorem tighten (h : Valid n H) (g : Valid n G) (p : Below n H G) :
    Below n H (grouped n H G) ∧ Below n (grouped n H G) G := by
  constructor
  · intro k l
    obtain ⟨_,a,b,_⟩ := rightSpec H l
    rw [←b]
    exact h.ordered (markSpec g H l).1 a
  intro k l
  obtain ⟨a,b,_⟩ := rightSpec H l
  have u := p _ (markBound g H l)
  have z := (markSpec g H l).2.1
  have := g.ordered a b
  unfold grouped;omega

theorem groupValid (h : Valid n H) (g : Valid n G) (p : Below n H G) :
    Valid n (grouped n H G) := by
  constructor
  · intro k l
    have := (tighten h g p).2 k l;have := g.fits k l;omega
  intro i l
  exact h.ordered (markOrder h g (by omega : i≤n) l (h.down _ l)) (markBound g H l)

theorem groupTight (h : Valid n H) (g : Valid n G) (p : Below n H G)
    (a : k≤n) (start : headAt (grouped n H G) k) :
    grouped n H G k=H k := by
  have low := (tighten h g p).1 k a
  by_cases z : k≤mark n H G k
  · exact Nat.le_antisymm (h.ordered z (markBound g H a)) low
  have l : k-1≤n := by omega
  have t := (rightSpec H l).1
  have q := g.ordered (by omega : mark n H G k≤rightRun n H (k-1)) (rightSpec H l).2.1
  rw [(markSpec g H a).2.1] at q
  have e : mark n H G k≤mark n H G (k-1) :=
    leftOrder g (rightSpec H a).2.1 (rightSpec H l).2.1 q
  have u := h.ordered e (markBound g H l)
  rcases start with r|⟨_,r⟩
  · omega
  unfold fall grouped at r
  rw [show k-1+1=k by omega] at r;omega

theorem groupCoarse (h : Valid n H) (g : Valid n G) (p : Below n H G) :
    Coarse n H (grouped n H G) := by
  refine ⟨groupValid h g p,(tighten h g p).1,fun _ => groupTight h g p,?_⟩
  intro k l d
  rcases d with r|⟨u,d⟩
  · exact .inl r
  right
  refine ⟨u,?_⟩
  unfold fall at *
  rw [show k-1+1=k by omega] at d ⊢
  by_cases q : H k < H (k-1)
  · exact q
  have e := markOrder h g l (by omega : k-1≤n) (by omega)
  have := h.ordered e (markBound g H (by omega : k-1≤n))
  unfold grouped at d;omega

theorem headStrict (h : Valid n H) (a : i<j) (l : j≤n) (b : headAt H j) : H j<H i := by
  have := h.ordered (by omega : i≤j-1) (by omega)
  unfold headAt fall at b
  rw [show j-1+1=j by omega] at b;omega

theorem groupCount (h : Valid n H) (g : Valid n G) (p : Below n H G) :
    cnt n (fall (grouped n H G)) ≤ cnt n (fall G) := by
  let F := grouped n H G
  have z : cnt (n+1) (headAt F)≤cnt (n+1) (headAt G) := by
    apply mapCnt (mark n H G)
    · intro i l _
      exact ⟨Nat.lt_succ_of_le (markBound g H (by omega)),(markSpec g H (by omega)).2.2⟩
    intro i j a b u v e
    have eq : F i=F j := congrArg H e
    rcases Nat.lt_trichotomy i j with t|t|t
    · have := headStrict (groupValid h g p) t (by omega) v;unfold F at *;omega
    · exact t
    have := headStrict (groupValid h g p) t (by omega) u;unfold F at *;omega
  rw [headCount,headCount] at z
  exact Nat.le_of_succ_le_succ z

#print axioms groupCoarse
#print axioms groupCount
end GridCost
