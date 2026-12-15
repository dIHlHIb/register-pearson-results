import BinaryMix
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}


/-- An input with at most 2^24 constant pieces on each side, a
fixed window norm, and a specified number of isolated hits. -/
def Demonstration (p t : Int) (letters k : Nat) :=
  ∃ (x y : Seq) (n : Nat) (E : Int),
    n≤281474976710656 ∧ 0<E ∧ 0<cov 281474976710656 y y ∧
    (∀ i, x i=0 ∨ x i=1 ∨ x i=letters) ∧
    Pieces x (281474976710656+n) 16777215 ∧ Pieces y 281474976710656 16777215 ∧
    separated x y 281474976710656 n 16777216 p t ∧
    (∀ i, i≤n → varAt 281474976710656 x i=E) ∧
    (∀ i, i≤n → (accepted x y 281474976710656 p t i=true ↔ i%2=0)) ∧
    n+1=2*k ∧ outputs x y 281474976710656 n p t=k

private theorem demo {X pad : Nat} {p t : Int}
    (layout : Layout 281474976710656 P X 699050 1398100 2097150 pad q)
    (u : Nat) (A : Int) (room : q*P+1≤16777215)
    (vx : 0<varX 281474976710656 P X 2097150 u)
    (vy : 0<mixNorm 281474976710656 (1398100*P) (q*P) A 18446744073709551616)
    (num : 699050*P=2*k)
    (guard : ∀ z, z=1 ∨ z= -1 →
      let E := varX 281474976710656 P X 2097150 u*
        mixNorm 281474976710656 (1398100*P) (q*P) A 18446744073709551616
      let C := 6*crossX 281474976710656 P X 1398100 2097150 q u A 18446744073709551616 z
      MarginGap.Gap 16777216 p t E C ∧ (MarginGap.test p t E C=true ↔ z=1)) :
    Demonstration p t u k := by
  have pos := Nat.mul_pos layout.runs (Nat.lt_of_lt_of_le layout.pos layout.limit)
  obtain ⟨len,⟨cx,sz,tx⟩,⟨cy,sz',ty⟩,sep,ans,e⟩ :=
    layout.certify u A 18446744073709551616 p t 16777216 guard
  have yp := (layout.law u A 18446744073709551616 (i:=0) pos).2.1
  rw [num,Nat.mul_div_cancel_left _ (by decide : 0<2)] at ans
  refine ⟨_,_,_,_,len,vx,?_,letters _ _ _ _ _,⟨cx,by omega,tx⟩,⟨cy,by omega,ty⟩,sep,e,?_,by omega,?_⟩
  · rw [yp]; exact vy
  · intro i hi
    obtain ⟨a,b,c⟩ := layout.law u A 18446744073709551616 (i:=i) (by omega)
    unfold accepted energy
    rw [a,b,c]
    have v := (guard (signed i) (by unfold signed; split <;> simp)).2
    exact v.trans (by unfold signed; split <;> omega)
  rw [num]
  exact ans

theorem nearZero :
    Demonstration 1 4096 1 2932028211200 := by
  apply demo (P:=8388608) (X:=8388606) (pad:=263882807443456) (q:=1)
    (by constructor <;> decide) 1 9755744812739554 (by decide) (by decide) (by decide) (by decide)
  intro z hz
  rcases hz with rfl|rfl <;> dsimp only [MarginGap.Gap] <;> decide
#print axioms nearZero

theorem binaryHalf :
    Demonstration 1 2 1 22906470400 := by
  apply demo (P:=65536) (X:=32768) (pad:=281337537888256) (q:=255)
    (by constructor <;> decide) 1 431896073577523543 (by decide) (by decide) (by decide) (by decide)
  intro z hz
  rcases hz with rfl|rfl <;> dsimp only [MarginGap.Gap] <;> decide
#print axioms binaryHalf

theorem threeLetters :
    Demonstration 1 2 512 1466014105600 := by
  apply demo (P:=4194304) (X:=2097152) (pad:=272678892077056) (q:=3)
    (by constructor <;> decide) 512 69926726625457396 (by decide) (by decide) (by decide) (by decide)
  intro z hz
  rcases hz with rfl|rfl <;> dsimp only [MarginGap.Gap] <;> decide
#print axioms threeLetters
end BinaryPearson
