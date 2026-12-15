import QuadCost
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {N t D a : Nat}

def penalty (N m : Nat) := N/2-N/(m+2)
theorem lowPrice (h : 2≤m) : ∀ i,
    N/2+penalty N m≤amount N m i+penalty N m*i := by
  intro i
  have u : N/(m+2)≤N/4 := Nat.div_le_div_left (show 4≤m+2 by omega) (by decide : 0<4)
  have le : N/2-N/(m+2)≤N/2 := Nat.sub_le _ _
  unfold penalty
  by_cases z : 3≤i
  · have := Nat.mul_le_mul_left (N/2-N/(m+2)) z;omega
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> simp [amount] <;> omega

theorem quadLaw {W : List Nat} (two : 2≤W.length) (ok : LaneWorks W t N D) :
    t*(N/2+penalty N W.length)≤2*D+penalty N W.length*slots W :=
  quadLanes (lowPrice two) ok

theorem twoLane (size : b≤a) (N D : Nat) :
    let p := 2^a-1
    let q := 2^b-1
    LaneWorks [a,b] p N D ↔ q*(N/4)+(p-q)*(N/2)≤2*D := by
  dsimp only
  let p := 2^a-1
  let q := 2^b-1
  have bound : q≤p := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) size) _
  change LaneWorks [a,b] p N D ↔ q*(N/4)+(p-q)*(N/2)≤2*D
  constructor
  · intro ok
    have z := quadLaw (by simp : 2≤[a,b].length) ok
    have e : slots [a,b]=p+q := by simp [p,q,slots]
    rw [e] at z
    change p*(N/2+(N/2-N/4))≤2*D+(N/2-N/4)*(p+q) at z
    rw [Nat.mul_add,Nat.mul_add _ p q,Nat.mul_comm _ p,Nat.mul_comm _ q] at z
    have l := Nat.mul_le_mul_right (N/2) bound
    have h := Nat.mul_le_mul_left q (show N/4≤N/2 by omega)
    rw [Nat.mul_sub q (N/2) (N/4)] at z
    rw [Nat.sub_mul p q (N/2)];omega
  intro cost
  have v := ((start N (N/2+1) (N/4+1)).more
    (a:=1) (c:=1) (L:=N/4) (by unfold FitsRow;rw [Nat.mul_one,Nat.mul_one];omega) q).more
    (a:=1) (c:=0) (L:=N/2) (by unfold FitsRow;rw [Nat.mul_zero,Nat.mul_one];omega) (p-q)
  simp only [Nat.zero_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.add_sub_of_le bound] at v
  exact layeredLanes (L:=[a]) (M:=[b]) (by omega) (by omega) v
    (by simp [slots,p]) (by simp [slots,q]) cost

theorem eightLevels :
    (∀ D, LaneWorks [8,3] 256 255 D → 16064≤D) ∧ LaneWorks [8,3] 256 255 16096 ∧
    (∀ D, LaneWorks [8,1,2] 256 255 D → 16142≤D) ∧ LaneWorks [8,1,2] 256 255 16160 ∧
    (∀ D, LaneWorks [8,1,1,1] 256 255 D → 16171≤D) ∧ LaneWorks [8,1,1,1] 256 255 16192 := by
  refine ⟨?_,eightThree,?_,eightOneTwo,?_,eightBits⟩
  · intro D h
    have s := quadLaw (by decide : 2≤[8,3].length) h
    change 48896≤2*D+64*262 at s
    omega
  · intro D h
    have s := quadLaw (by decide : 2≤[8,1,2].length) h
    change 51968≤2*D+76*259 at s
    omega
  intro D h
  have s := quadLaw (by decide : 2≤[8,1,1,1].length) h
  change 54272≤2*D+85*258 at s
  omega
#print axioms quadLaw
#print axioms twoLane
#print axioms eightLevels

end RegisterLimit.Weighted
