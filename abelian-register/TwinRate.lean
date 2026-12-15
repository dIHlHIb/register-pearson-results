import TwinInner
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}
variable {B : Nat}
variable {p v : List (Nat → G)} {C M : Nat}

variable {A I W Y : Nat}
theorem adaptiveRate (e : Limited N (labels q l) b)
    (hi : 0≤direction N (labels q l))
    (sm : U<(N:Int)*(labels q l).length-(N:Int)*(3*L:Nat))
    (p : Clip N (labels q l) b U E) (lp : 0<L) (ep : 10*L≤E) :
    ∃ W Y : Nat, 0<W ∧ 0<Y ∧ L*W≤2*Y ∧ Y≤E ∧ (Y:Int)≤direction N (labels q l) ∧
      (E≤L*W ∨ direction N (labels q l)≤((L*W:Nat):Int)) ∧
      ∃ g, alphabet N l g ∧ 0<(q g).natAbs ∧ (q g).natAbs≤W := by
  have high := mustSpend e p sm hi
  let Y := min E (direction N (labels q l)).toNat
  have big : L≤Y := by unfold Y;omega
  let W := Y/L+1
  have lo : Y≤L*W := by
    have := Nat.div_add_mod Y L
    have := Nat.mod_lt Y lp
    unfold W;rw [Nat.mul_succ];omega
  have up : L*W≤2*Y := by
    have := Nat.mul_div_le Y L
    unfold W;rw [Nat.mul_succ];omega
  have wp : 0<W := Nat.succ_pos _
  have side : E≤L*W ∨ direction N (labels q l)≤((L*W:Nat):Int) := by unfold Y at lo;omega
  have few : heavy N W (labels q l)<L := by
    rcases side with h|h
    · exact rare e p sm (by omega) wp h (by omega)
    by_cases a : L≤heavy N W (labels q l)
    · obtain ⟨d,m,g⟩ := heavyMoves e wp a
      have := (mustPay e p sm m hi (by omega) 0 (by rw [Int.zero_mul];omega)).2
      omega
    omega
  have many := manyPositive e p sm hi
  obtain ⟨g,⟨mem,pos,cap⟩,_⟩ := findActive (alphabet N l) q N W 0 l
    (fun f hf => .inr ⟨f,hf,N,Nat.le_refl _,.inl rfl⟩) (by rw [Nat.mul_zero];omega)
  exact ⟨W,Y,wp,by omega,up,by unfold Y;omega,by unfold Y;omega,side,g,mem,by omega,by omega⟩
#print axioms adaptiveRate


theorem adaptivePacking {s : Nat} (gp : 0<A) (cap : A≤W)
    (le : M≤K*L) (up : L*W≤2*Y) (en : 10*((4*s+1)*K)≤V) (mp : 0<M) :
    ∃ I X, 0<I ∧ M<V*(X/I+1) ∧ 4*s*W≤I*A ∧ 5*(X*A)≤Y := by
  let I := 4*s*W/A+1
  let X := Y/(5*A)
  let J := X/I+1
  have ip : 0<I := Nat.succ_pos _
  have i : 4*s*W≤I*A := by
    have := Nat.div_add_mod (4*s*W) A
    have := Nat.mod_lt (4*s*W) gp
    unfold I;rw [Nat.succ_mul (4*s*W/A),Nat.mul_comm _ A];omega
  have u : I*A≤(4*s+1)*W := by
    have := Nat.div_mul_le_self (4*s*W) A
    unfold I;rw [Nat.succ_mul (4*s*W/A),Nat.succ_mul (4*s)];omega
  have f : X<J*I := by
    have := Nat.div_add_mod X I
    have := Nat.mod_lt X ip
    unfold J;rw [Nat.succ_mul,Nat.mul_comm _ I];omega
  have a : Y<J*I*(5*A) := by
    have := Nat.div_add_mod Y (5*A)
    have := Nat.mod_lt Y (show 0<5*A by omega)
    have k := Nat.mul_le_mul_right (5*A) f
    rw [Nat.succ_mul] at k
    unfold X at k
    rw [Nat.mul_comm _ (5*A)] at k;omega
  refine ⟨I,X,ip,?_,i,by rw [←Nat.mul_assoc,Nat.mul_comm 5 X,Nat.mul_assoc];exact Nat.div_mul_le_self Y _⟩
  have h : M*Y<V*J*Y := calc
    _ < M*(J*I*(5*A)) := Nat.mul_lt_mul_of_pos_left a mp
    _ ≤ K*L*(J*I*(5*A)) := Nat.mul_le_mul_right _ le
    _ = (K*L*J*5)*(I*A) := by ac_rfl
    _ ≤ (K*L*J*5)*((4*s+1)*W) := Nat.mul_le_mul_left _ u
    _ = (K*J*5*(4*s+1))*(L*W) := by ac_rfl
    _ ≤ (K*J*5*(4*s+1))*(2*Y) := Nat.mul_le_mul_left _ up
    _ = 10*((4*s+1)*K)*J*Y := by rw [show 10=5*2 by decide];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ en)
  exact Nat.lt_of_mul_lt_mul_right h
#print axioms adaptivePacking
end RegisterLimit
