import ResidueTest
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] small
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int} {J : Nat}

abbrev Dual (J : Nat) := Fin (2^J) × Fin 2
local instance laneGroup (J : Nat) : Group (Fin (2^J)) := RegisterBridge.cyclicGroup _
local instance dualGroup (J : Nat) : Group (Dual J) := productGroup _ _

def main (J : Nat) : Dual J := (Fin.ofNat' _ 1,0)
def side (J : Nat) : Dual J := (0,1)

theorem axesWide (J : Nat) : Axes (main J) (side J) := by
  rintro ⟨x,y⟩
  refine ⟨x.val,?_⟩
  have a : mul (main J) x.val=(x,0) := by
    rw [main,prodMul];apply Prod.ext <;> apply Fin.ext <;>
      simp only [cycTimes,Fin.val_zero,Fin.val_ofNat',Nat.mod_mul_mod,Nat.one_mul,
        Nat.zero_mul,Nat.zero_mod,Nat.mod_eq_of_lt x.isLt]
  rw [a]
  have v : y=0 ∨ y=1 := by
    rcases show y.val=0 ∨ y.val=1 by omega with h|h
    · exact .inl (Fin.ext h)
    exact .inr (Fin.ext h)
  rcases v with rfl|rfl
  · exact .inl rfl
  right;exact Prod.ext (rightZero _).symm (zero_add _).symm

def entry (J : Nat) (z : Int) (b : Bool) : Dual J :=
  (⟨(z%((2^J:Nat):Int)).toNat,by
     have p := Nat.two_pow_pos J
     have h := Int.emod_lt z (show ((2^J:Nat):Int)≠0 by omega)
     simp only [Int.natAbs_ofNat] at h;omega⟩,if b then 1 else 0)

def book (J : Nat) (f : Row) (i : Nat) := entry J (f.m i) (f.bit i)

theorem entryAdd (J : Nat) (x z : Int) (b c : Bool) :
    entry J (x+z) (xor b c)=entry J x b+entry J z c := by
  apply Prod.ext
  · change (entry _ _ _).1 = (entry _ _ _).1 + (entry _ _ _).1
    apply Fin.ext
    rw [Fin.val_add];simp only [entry]
    have p := Nat.two_pow_pos J
    have ne : ((2^J:Nat):Int)≠0 := by omega
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod,Int.natCast_add,Int.toNat_of_nonneg (Int.emod_nonneg _ ne),
      Int.toNat_of_nonneg (Int.emod_nonneg _ ne),Int.toNat_of_nonneg (Int.emod_nonneg _ ne)]
    exact Int.add_emod _ _ _
  cases b <;> cases c <;> apply Fin.ext <;> rfl

theorem entryNat (J i : Nat) (b : Bool) :
    entry J i b=(Fin.ofNat' _ i,if b then 1 else 0) := by
  apply Prod.ext
  · apply Fin.ext;unfold entry
    simp only [Fin.val_ofNat',←Int.ofNat_emod];omega
  rfl

theorem entryZero (J : Nat) : entry J 0 false=0 := by
  rw [←Int.natCast_zero,entryNat]
  apply Prod.ext
  · apply Fin.ext;change (Fin.ofNat' (2^J) 0).val=0;simp
  rfl

theorem entrySide (J : Nat) : entry J 0 true=side J := by
  have a := congrArg Prod.fst (entryZero J)
  exact Prod.ext a rfl

theorem sideTwice (J : Nat) : side J+side J=0 :=
  Prod.ext (zero_add (0:Fin (2^J))) (show (1:Fin 2)+1=0 by decide)

def Window (R : Int) (s : List Row) (dec : Decoder) (D : Nat) :=
  ∀ x z b, Run s x z b → 0≤x-dec (z%R) b ∧ x-dec (z%R) b≤D

abbrev Band := Window 1024

#print axioms axesWide
end RegisterLimit.Weighted
