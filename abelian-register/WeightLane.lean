import WeightCost
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {t N C D P : Nat}

local instance axisLinks (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

theorem circleAxis (b : Nat) :
    letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
    ∃ g : Fin (2^b), mul g (2^b)=0 ∧ (∀ y, ∃ i, y=mul g i) := by
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
  let d := Fin.ofNat' (2^b) 1
  refine ⟨d,(cyclicExp (2^b)).2.1 d,?_⟩
  intro x
  refine ⟨x.val,Fin.ext ?_⟩
  unfold d
  rw [cycTimes,Fin.val_ofNat',Nat.mod_mul_mod,Nat.one_mul,Nat.mod_eq_of_lt x.isLt]

theorem flagLower (price : ∀ i, C≤gapAt N w i+P*i)
    (ok : LaneWorks [b,1] t N D) : t*C≤2*D+P*(2^b-1+w) := by
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
  letI : Group (layout [1]).carrier := (layout [1]).group
  obtain ⟨d,z,gen⟩ := circleAxis b
  let a : (layout [1]).carrier := ((1 : Fin 2),(0 : Fin 1))
  have bit : a+a=0 := by rfl
  have values (y : (layout [1]).carrier) : y=0 ∨ y=a := by
    rcases y with ⟨⟨i,v⟩,⟨l,u⟩⟩
    change i<2 at v
    change l<1 at u
    have : l=0 := by omega
    subst l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  have zero (i) : mul (0 : (layout [1]).carrier) i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [mul,ih,zero_add]
  have p : Axes (d,(0 : (layout [1]).carrier)) (0,a) := by
    rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := gen x
    refine ⟨i,?_⟩
    rw [prodMul,zero]
    rcases values y with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr (Prod.ext (rightZero _).symm (zero_add _).symm)
  refine lower p (Prod.ext (zero_add _) bit) ?_ price ok
  rw [prodMul,z,zero];rfl

theorem bytePrice : ∀ i, 91≤gapAt 255 3 i+10*i := by
  intro i
  by_cases le : i<10
  · exact (show ∀ i : Fin 10, 91≤gapAt 255 3 i.val+10*i.val by decide) ⟨i,le⟩
  omega

theorem tenOneBand (ok : LaneWorks [10,1] 256 255 D) : 6518≤D := by
  have s := flagLower bytePrice ok
  change 23296≤2*D+10260 at s
  omega

theorem familyBand (ok : LaneWorks [b,1] t 255 D) :
    91*t≤2*D+10*(2^b+2) := by
  have s := flagLower bytePrice ok
  rw [Nat.mul_comm] at s
  have : 0<2^b := Nat.pow_pos (by decide)
  omega

#print axioms flagLower
#print axioms tenOneBand
#print axioms familyBand

end RegisterLimit.Weighted
