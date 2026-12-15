import BoostJoin
namespace RegisterLimit
variable {R M E K L P V X J t N D B : Nat}
def q4 (K : Nat) := K*K*K*K
def block (K : Nat) := (2*q4 K)*K
def charge (K : Nat) := (1600*(block K*(100*K)))+1

theorem q4pos (k : 0<K) : 0<q4 K :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos k k) k) k
theorem blockPos (k : 0<K) : 0<block K := Nat.mul_pos (Nat.mul_pos (by decide) (q4pos k)) k

theorem pickSize (kp : 0<K) (b : charge K<B) (sm : B*B≤1600*M) :
    ∃ X, 0<X ∧ M≤block K*X ∧ block K*X≤2*M ∧ Room M K (charge K) X := by
  have u : 0<block K := blockPos kp
  have c : 0<charge K := by unfold charge;omega
  have p : 1600*block K≤charge K := by
    have e := Nat.mul_le_mul_left (block K) (show 1≤100*K by omega)
    rw [Nat.mul_one] at e;unfold charge;omega
  have f : B≤B*B := by
    have z := Nat.mul_le_mul_left B (show 1≤B by omega)
    rwa [Nat.mul_one] at z
  let X := M/block K+1
  have le : M≤block K*X := by
    have a := Nat.div_add_mod M (block K)
    have d := Nat.mod_lt M u
    unfold X;rw [Nat.mul_succ];omega
  have hi : block K*X≤2*M := by
    have := Nat.mul_div_le M (block K)
    unfold X;rw [Nat.mul_succ];omega
  have xp : 0<X := Nat.succ_pos _
  have gap : 1600*(M*(100*K))<charge K*X := calc
    _ ≤ 1600*(block K*X*(100*K)) := Nat.mul_le_mul_left 1600 (Nat.mul_le_mul_right _ le)
    _ = (1600*(block K*(100*K)))*X := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold charge;omega) xp
  refine ⟨X,xp,le,hi,kp,c,gap,?_⟩
  have h (r : Nat) (y : charge K<r) (j : r*r≤1600*M) :
      100*K*r≤X := by
    have z : (100*K*r)*r≤X*r := calc
      _ = 100*K*(r*r) := by ac_rfl
      _ ≤ 100*K*(1600*M) := Nat.mul_le_mul_left _ j
      _ = 1600*(M*(100*K)) := by ac_rfl
      _ ≤ charge K*X := Nat.le_of_lt gap
      _ ≤ r*X := Nat.mul_le_mul_right _ (Nat.le_of_lt y)
      _ = X*r := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right z (by omega)
  intro r j
  by_cases t : charge K<r
  · exact h r t j
  exact Nat.le_trans (Nat.mul_le_mul_left _ (show r≤B by omega)) (h B b sm)

theorem tenBudget (rp : 0<R) (k : K=20*R)
    (hi : block K*X≤2*M) (a : M≤R*t) :
    10*(2*X*q4 K)≤t := by
  apply Nat.le_of_mul_le_mul_left (c:=R) _ rp
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  have z := Nat.le_trans hi (Nat.mul_le_mul_left 2 a)
  have eq : 2*(R*(10*(2*X*q4 K)))=block K*X := by
    unfold block
    rw [show 20=2*10 by decide] at k
    rw [k];ac_rfl
  rw [eq]; exact z

#print axioms pickSize
theorem makeFrame (kp : 0<K) (xp : 0<X) (le : M≤block K*X)
    (ep : 0<E) (em : E≤M) (large : 10*(2*X*q4 K)≤E) :
    Frame M E K (2*X*q4 K) (2*X*K*K*K) (2*X*K) (q4 K) X := by
  have vp := q4pos kp
  have pos : 0<2*X*K := Nat.mul_pos (by omega) kp
  have pp := Nat.mul_pos (Nat.mul_pos pos kp) kp
  have u : 0<2*X*q4 K := Nat.mul_pos (by omega) vp
  have thin : M≤2*X*K*K*K*(K*K) := by
    rw [show 2*X*K*K*K*(K*K)=block K*X by unfold block q4;ac_rfl];exact le
  have c : 2≤2*X*K := by
    have a := Nat.mul_le_mul_left (2*X) kp
    rw [Nat.mul_one] at a;omega
  have d : 2*X*K≤2*X*q4 K := by
    have a := Nat.mul_le_mul_left K kp
    have b := Nat.mul_le_mul_left (K*K) kp
    have g := Nat.mul_le_mul_left (K*K*K) kp
    rw [Nat.mul_one] at a b g
    exact Nat.mul_le_mul_left (2*X) (by unfold q4;omega)
  refine ⟨ep,kp,u,pp,vp,xp,?_,thin,?_,?_,?_,d,?_,Nat.le_refl _,?_,by omega⟩
  · rw [show 2*X*q4 K*K=block K*X by unfold block;ac_rfl];omega
  · apply Nat.le_of_eq;unfold q4;ac_rfl
  · apply Nat.le_of_eq;unfold q4;ac_rfl
  · have a := Nat.mul_le_mul_left (2*X) kp
    rw [Nat.mul_one] at a;omega
  · rw [show 2*X*K*q4 K=block K*X by unfold block;ac_rfl];omega
  have s : K*K<2*X*K*K*K := by
    have z := Nat.mul_lt_mul_of_pos_right (show 1<2*X*K by omega) (Nat.mul_pos kp kp)
    rw [Nat.one_mul,←Nat.mul_assoc] at z;exact z
  exact Nat.lt_of_le_of_lt thin (Nat.mul_lt_mul_of_pos_left s pp)

theorem ratioLaw {G : Type} [UniqueSum.Group G] (p : Exponent G E)
    (ok : Achieves G t N D) (rp : 0<R) (a : sizeOfGroup G≤R*t) (b : sizeOfGroup G≤R*E) :
    frontier N t E ≤ ((2*D+N*(2*charge (20*R)):Nat):Int) := by
  obtain ⟨r,s,j⟩ := necessary p ok
  let K := 20*R
  by_cases big : charge K<r
  · obtain ⟨x,xp,le,hi,room⟩ := pickSize (show 0<K by unfold K;omega) big
      (show r*r≤1600*sizeOfGroup G from s)
    obtain ⟨g,hg⟩ := p.element
    have f := tenBudget rp rfl hi b
    have e := makeFrame room.kp xp le p.1 hg.bound f
    exact boundedRegister e room p.2.1 ok f (tenBudget rp rfl hi a)
  have v := Nat.mul_le_mul_left N (show r≤charge (20*R) by exact Nat.le_of_not_lt big)
  rw [←Nat.mul_assoc N,Nat.mul_comm N 2,Nat.mul_assoc];omega

#print axioms makeFrame
#print axioms ratioLaw
end RegisterLimit
