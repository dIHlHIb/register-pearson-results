import TraceBoundary
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw
abbrev Col := Nat × Seq

def sign (c : Col) : Int := if c.2 0=0 then c.1 else -(c.1:Int)
def bit (c : Col) : Seq := fun i => if c.2 0=c.2 (i+1) then 0 else 1
def loss (bs : List Col) (i : Nat) := signedSum bs (i+1)-signedSum bs 0

def traceBits (n : Nat) (tail : Seq) : List Col → Seq
  | [] => tail
  | b::bs => cat n (bit b) (traceBits n tail bs)

def levels : List Col → Int → List Int
  | [],_ => []
  | c::cs,a => (a-sign c)::levels cs (a-sign c)

theorem count (cs : List Col) (a : Int) : (levels cs a).length=cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons => simp only [levels,List.length_cons, *]

theorem signs (cs : List Col) (good : ∀ b ∈ cs, binary b.2) :
    (cs.map sign).sum= -signedSum cs 0 := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    have h := good b (by simp) 0
    rw [List.map_cons,List.sum_cons,ih (by intro d hd;exact good d (by simp [hd]))]
    obtain ⟨w,b⟩ := b
    change b 0=0 ∨ b 0=1 at h
    rcases h with h|h <;> simp [signedSum,sign,h] <;> omega

theorem readout (cs : List Col) (a : Int) (n i : Nat) (tail : Seq) (hi : i<n)
    (good : ∀ b ∈ cs, binary b.2) :
    let x := traceBits n tail cs
    2*slope x n i (levels cs a)=loss cs i-2*(a*x i)+2*((a-(cs.map sign).sum)*tail i) := by
  induction cs generalizing a with
  | nil => simp [traceBits,levels,slope,loss,signedSum];omega
  | cons c cs ih =>
    have g := good c (by simp)
    have id : 2*(sign c*bit c i)=loss (c::cs) i-loss cs i := by
      have u := (flipColumn _ _ c.1 (g 0) (g (i+1))).2
      obtain ⟨w,b⟩ := c
      simp only [sign,bit,loss,signedSum] at *
      omega
    have t := ih (a-sign c) (by intro d hd;exact good d (by simp [hd]))
    let y := traceBits n tail cs
    have e : traceBits n tail (c::cs) i=bit c i := by simp [traceBits,cat,hi]
    have v : traceBits n tail (c::cs) (i+n)=y i := by
      rw [Nat.add_comm]; exact congrFun (shiftCat _ _ _) i
    have s : shift (traceBits n tail (c::cs)) n=y := shiftCat _ _ _
    dsimp only
    rw [levels,slope,s,v,e,List.map_cons,List.sum_cons,
      show a-(sign c+(cs.map sign).sum)=a-sign c-(cs.map sign).sum by omega]
    unfold y at *
    simp only [Int.mul_add,Int.sub_mul,Int.mul_sub] at t ⊢
    omega

theorem slice (cs : List Col) (n : Nat) (tail : Seq) :
    shift (traceBits n tail cs) (cs.length*n)=tail := by
  induction cs with
  | nil => funext i; simp [traceBits,shift]
  | cons b bs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ n,traceBits]
    have u (f : Seq) (j : Nat) : shift f (n+j)=shift (shift f n) j := by
      funext i; simp [shift,Nat.add_assoc]
    rw [u,shiftCat,ih]

theorem bitText (cs : List Col) (n : Nat) (tail : Seq) (ok : binary tail) :
    binary (traceBits n tail cs) := by
  induction cs with
  | nil => exact ok
  | cons b cs ih =>
    intro i;rw [traceBits,cat]
    split
    · unfold bit;split <;> simp
    exact ih _

#print axioms count
#print axioms signs
#print axioms readout
#print axioms slice
#print axioms bitText
end TripleSearch.Trace
