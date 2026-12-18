import TopTrim
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


def Both (s : List Row) (d v : Int) := ∀ b, Bid s d b v

theorem Both.add (h : Both s d x) (p : Bid t a b y) : Both (s++t) (d+a) (x+y) := by
  intro c
  have := (h (xor c b)).add p
  simpa using this

theorem Both.perm (h : Both s d x) (p : s.Perm t) : Both t d x :=
  fun b => (h b).perm p

theorem tripleTrim {j : Row} {e l r : Int} {p : Bool} (X : Trim f e b) (Y : Trim g l c)
    (Z : Trim j r p) (v : e+l+r=2) :
    Bid [f,g,j] 10 (xor (xor (flip f) (xor (flip g) (flip j))) (xor b (xor c p))) 508 := by
  unfold Trim at *
  have s := X.add (Y.add Z)
  rw [show 4-e+(4-l+(4-r))=10 by omega,show 204-52*e+(204-52*l+(204-52*r))=508 by omega,
      xorSwap (flip g),xorSwap (flip f)] at s
  exact s

theorem topThree {j : Row} (X : Ordered f) (Y : Ordered g) (Z : Ordered j)
    (w : Trim f 1 b) (n : ¬Regular b g) : Both [f,g,j] 10 508 := by
  apply Classical.byContradiction;intro no
  have same {e l r : Int} {a h k : Bool} (v : Trim f e a) (u : Trim g l h) (t : Trim j r k)
      (d : e+l+r=2) {E L R : Int} {A H K : Bool} (V : Trim f E A) (U : Trim g L H)
      (T : Trim j R K) (D : E+L+R=2) : xor a (xor h k)=xor A (xor H K) := by
    have p := tripleTrim v u t d
    have q := tripleTrim V U T D
    let o := xor (flip f) (xor (flip g) (flip j))
    change Bid _ _ (xor o _) _ at p q
    apply Classical.byContradiction;intro neq
    apply no;intro z
    have e : z=xor o (xor a (xor h k)) ∨ z=xor o (xor A (xor H K)) := by
      generalize xor a (xor h k)=b₁ at *
      generalize xor A (xor H K)=b₂ at *
      revert neq;cases z <;> cases o <;> cases b₁ <;> cases b₂ <;> decide
    rcases e with rfl|rfl
    · exact p
    exact q
  obtain ⟨c,s⟩ := Z.trimOne
  obtain ⟨a,t⟩ := Y.trimOne
  have eq := same w t Z.none (by decide) X.none t s (by decide)
  have eq' : c=b := by revert eq;cases a <;> cases b <;> cases c <;> decide
  subst c
  apply n
  apply Y.byTrim b
  intro e v l u p
  rcases show e=0 ∨ e=1 ∨ e=2 by omega with rfl|rfl|rfl
  · have m := same w p s (by decide) w Y.none s (by decide)
    revert m;cases v <;> cases b <;> decide
  · have m := same w p Z.none (by decide) w Y.none s (by decide)
    revert m;cases v <;> cases b <;> decide
  have m := same X.none p Z.none (by decide) w Y.none s (by decide)
  revert m;cases v <;> cases b <;> decide

theorem topPick (l : s.length=136) (o : ∀ f∈s, Ordered f)
    (n : ∀ b, ¬Large s 129 (Regular b)) :
    ∃ t u, (t++u).Perm s ∧ u.length=133 ∧ Both t 10 508 := by
  cases s with
  | nil => contradiction
  | cons f s =>
    rw [List.length_cons] at l
    obtain ⟨b,w⟩ := (o f (by simp)).trimOne
    have y : ∃ g∈s, ¬Regular b g := by
      apply Classical.byContradiction
      intro h
      apply n b
      exact (show Large (f::s) 135 (Regular b) from
        ⟨s,Within.right [f] _,by omega,fun g m => Classical.byContradiction
          (fun no => h ⟨_,m,no⟩)⟩).reduce (by decide) (fun _ p => p)
    obtain ⟨g,m,k⟩ := y
    obtain ⟨v,p⟩ := Within.pick m
    have e := p.length_eq
    cases v with
    | nil => simp at e;omega
    | cons j v =>
      simp at e
      have J : j∈s := p.mem_iff.mp (by simp)
      exact ⟨[f,g,j],v,p.cons f,by omega,topThree (o f (by simp)) (o g (by simp [m]))
        (o j (by simp [J])) w k⟩


#print axioms topPick
end RegisterLimit.Readout
