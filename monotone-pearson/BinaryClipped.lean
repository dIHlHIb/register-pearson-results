import BinaryMarkers
import GridClip
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

open GridSearch
variable {z e w : Seq} {H : Int}
theorem clipPieces (H : Int) (p : Parts y W s) : Parts (clip H y) W s := by
  have ord {f : Seq} {m : Nat} (o : ordered f m) : ordered (clip H f) m := by
    rcases o with o|o
    · exact .inl (fun i hi => clipMono _ _ _ (o i hi))
    exact .inr (fun i hi => clipMono _ _ _ (o i hi))
  induction p with
  | single f m o => exact .single _ _ (ord o)
  | join h _ ih => exact .join (ord h) ih

theorem clippedFlux (pos : 0 ≤ H) (p : Parts y W s) (b : bits W x) :
    mag (total W (flux x (clip H y))) ≤ H * (2*(s:Int)) := by
  obtain ⟨v,bv,sv,cv⟩ := fromTemplate (clipPieces H p) b
  apply Int.le_trans cv
  have sv' : total W v ≤ 2*(s:Int) := by simpa using sv
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left sv' pos)
  rw [←left]
  apply mono
  intro i hi
  rcases bv i hi with a|a
  · simp [a]
  simp only [a,Int.one_mul,Int.mul_one,mag,GridSearch.clip,Int.max_def,Int.min_def]
  repeat' first | omega | split

def twoStep (x : Seq) : Seq := fun i => x (i+2)-x i

theorem clippedTwo (pos : 0 ≤ H) (p : Parts y W s) (b : bits (W+1) x) :
    mag (value W (twoStep x) (clip (2*H) y)) ≤ 8*(H*(s:Int)) := by
  let c := clip (2*H) y
  have a := clippedFlux (H:=2*H) (x:=x) (by omega) p (fun i hi => b i (by omega))
  have d := clippedFlux (H:=2*H) (x:=shift x 1) (by omega) p
    (fun i hi => b (1+i) (by omega))
  have u : value W (twoStep x) c=total W (flux x c)+total W (flux (shift x 1) c) := by
    rw [←Carrier.add]
    apply congrSum
    intro j _
    change (x (j+2)-x j)*c j=(x (j+1)-x j)*c j+
      (x (1+(j+1))-x (1+j))*c j
    rw [Nat.add_comm 1 j,Nat.add_comm 1 (j+1),←Int.add_mul]
    congr 1
    rw [show j+1+1=j+2 by omega]; omega
  rw [u]
  rw [show 2*H*(2*(s:Int))=4*(H*s) by change _ = 2*2*(H*s); ac_rfl] at a d
  unfold c at *
  unfold mag at *
  split at a <;> split at d <;> split <;> omega

theorem residue (pos : 0≤H) (h : charge H z y e i)
    (b : w i=0 ∨ w i=1 ∨ w i= -1) :
    4*H*mag (w i*(y i-clip (2*H) y i)) ≤ 64*marked H z w i + sq e i := by
  have en := RampEnergy.sqn (e i)
  have hp := RampEnergy.sqn H
  have t := RampEnergy.sqn (e i-2*H)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_left_comm (e i) 2,
    Int.mul_comm (e i) H,Int.mul_left_comm H 2,Int.mul_assoc] at t
  have young : 4*H*(e i-H) ≤ sq e i := by
    simp only [sq,Int.mul_sub,Int.mul_assoc]
    omega
  by_cases a : w i=0
  · simp only [a,Int.zero_mul,show mag 0=0 by decide,Int.mul_zero,sq,marked,ne_eq,not_true_eq_false,
        and_false,if_false,Int.zero_add]; omega
  rw [magMul,show mag (w i)=1 by rcases b with c|c|c <;> rw [c] <;> first | decide | omega,
    Int.one_mul]
  have r {d : Int} (l : mag (y i) ≤ d+H+e i) :
      4*H*mag (y i-clip (2*H) y i) ≤ 4*H*d+sq e i ∨
        mag (y i-clip (2*H) y i)=0 := by
    have u : mag (y i-clip (2*H) y i) ≤ d+(e i-H) ∨ mag (y i-clip (2*H) y i)=0 := by
      simp only [mag,GridSearch.clip,Int.max_def,Int.min_def] at l ⊢
      split at l <;> repeat' first | omega | split
    rcases u with u|u
    · left
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_left u (by omega))
      rw [Int.mul_add]; omega
    exact .inr u
  obtain ⟨c,_,u,v⟩ := h
  by_cases f : z i=0
  · rw [f,Int.mul_zero,Int.sub_zero] at c
    have p := r (d:=0) (by omega)
    simp only [marked,f,ne_eq,not_true_eq_false,false_and,if_false,Int.mul_zero,sq] at p ⊢
    rcases p with p|p
    · omega
    rw [p,Int.mul_zero]; omega
  have k : mag (y i) ≤ 16*H+H+e i := by
    have zt : z i=1 ∨ z i= -1 := by omega
    rcases zt with zt|zt <;> simp only [mag,zt,Int.mul_neg,Int.mul_one] at c ⊢ <;>
      split at c <;> split <;> omega
  rw [marked,if_pos ⟨f,a⟩]
  rcases r k with m|m
  · rwa [show 4*H*(16*H)=64*(H*H) by change _ = 4*16*(H*H); ac_rfl] at m
  rw [m,Int.mul_zero,sq]; omega

#print axioms clippedTwo
#print axioms residue
end BinaryPearson
