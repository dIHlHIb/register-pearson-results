import LayerRows
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Code msg Fits extend)
open Counting (count)
variable {H : Type} [Group H] {N t u v A B R D a c L : Nat}
local instance addPair (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

def Plan (N u v t A B R : Nat) := ∃ p q s,
  count t p=A ∧ count t q=B ∧ count t s=R ∧ ∀ i, i<t → FitsRow N u v (p i) (q i) (s i)

theorem start (N u v : Nat) : Plan N u v 0 0 0 0 :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,rfl,rfl,rfl,fun i h => by omega⟩

theorem Plan.more (p : Plan N u v t A B R) (f : FitsRow N u v a c L) (m : Nat) :
    Plan N u v (t+m) (A+m*a) (B+m*c) (R+m*L) := by
  induction m with
  | zero => simpa using p
  | succ m ih =>
    obtain ⟨x,y,z,l,q,s,w⟩ := ih
    rw [Nat.add_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    refine ⟨extend (t+m) a x,extend (t+m) c y,extend (t+m) L z,?_,?_,?_,?_⟩
    · rw [extendCount,l,Nat.add_assoc]
    · rw [extendCount,q,Nat.add_assoc]
    · rw [extendCount,s,Nat.add_assoc]
    intro i h
    by_cases b : i=t+m
    · simpa [extend,b] using f
    simpa [extend,b] using w i (by omega)

theorem layered (left : Achieves G j 1 0) (right : Achieves H k 1 0)
    (hu : 0<u) (hv : 0<v) (plan : Plan N u v t A B R)
    (l : A≤j) (r : B≤k) (cost : R≤2*D) : Achieves (G×H) t N D := by
  obtain ⟨a,b,s,rfl,rfl,rfl,works⟩ := plan
  obtain ⟨f,m,p⟩ := slotRead left l
  obtain ⟨q,n,h⟩ := slotRead right r
  let enc : Code (G×H) := fun i x => (f i (coarse u (a i) x),q i (fine u v (a i) (b i) x))
  refine ⟨enc,fun z => u*m z.1+v*n z.2+D,?_⟩
  intro x hx
  let y (i) := coarse u (a i) (x i)
  let z (i) := fine u v (a i) (b i) (x i)
  have eq (j) : msg j enc x=(msg j f y,msg j q z) := by
    induction j with
    | zero => rfl
    | succ i ih =>
      change enc i (x i)+msg i enc x=_
      rw [ih];rfl
  have pe := p y (fun i _ => Nat.min_le_right _ _)
  have he := h z (fun i _ => Nat.min_le_right _ _)
  have fit (i) (le : i<t) : u*y i+v*z i≤x i ∧ x i≤u*y i+v*z i+s i :=
    digitBounds hu hv (works i le) (hx i le)
  have lo := Counting.mono t (fun i => u*y i+v*z i) x (fun i hi => (fit i hi).1)
  have hi := Counting.mono t x (fun i => u*y i+v*z i+s i) (fun i hj => (fit i hj).2)
  rw [Counting.add,Counting.scale,Counting.scale] at lo
  rw [Counting.add,Counting.add,Counting.scale,Counting.scale] at hi
  rw [eq]
  dsimp only
  rw [pe,he];omega
#print axioms Plan.more
#print axioms layered

end RegisterLimit.Weighted
