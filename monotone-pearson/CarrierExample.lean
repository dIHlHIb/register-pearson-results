import CarrierCertificate
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}


namespace Example

def template : Seq := fun i =>
  if 8≤i ∧ i<10 then -1 else if 10≤i ∧ i<12 then -7 else
  if 20≤i ∧ i<22 then 4 else if i=23 then 8 else 0

def small : Data where
  phases := 2
  period := 4
  width := 24
  carrier := 1
  rounds := 2
  padding := 12
  spike := 2
  height := fun i => 2^i
  base := fun _ => 4
  ripple := fun _ => 4
  template := template

theorem fits : small.Fits := by
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide,by decide⟩
  constructor
  · intro i hi nz
    change i<20 at hi
    change template i≠0 at nz
    change 8≤i ∧ i<12
    unfold template at nz
    split at nz <;> omega
  intro l k hl hk
  change l<1 at hl
  change k<4 at hk
  have := show ∀ i : Fin 4, template (23-i.val)=4+mask 2 i.val*4 by decide
  rw [show l=0 by omega,Nat.zero_mul,Nat.zero_add]
  exact this ⟨k,hk⟩

theorem full :
    outputs small.text small.template 24 7 1 4=3 ∧ separated small.text small.template 24 7 9 1 4 := by
  have g : small.Geometric 1 2 := by
    intro i _
    change 1*(2:Int)^(i+1)=2*(2:Int)^i
    rw [Int.one_mul,Int.pow_succ,Int.mul_comm]
  have h : small.Guard 9 1 4 0 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact small.geometricReport (G:=9) (p:=1) (q:=4) fits (by decide) g
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h

theorem checked :
    Pieces small.text 31 32 ∧ Pieces small.template 24 9 ∧
    outputs small.text small.template 24 7 1 4=3 ∧ separated small.text small.template 24 7 9 1 4 ∧
    0<small.level 0 ∧ ∀ i, i≤7 →
      let v := cov 24 (shift small.text i) (shift small.text i)
      small.level 0≤v ∧ v≤(2:Int)^4*small.level 0 := by
  have g : small.Geometric 1 2 := by
    intro i _
    change 1*(2:Int)^(i+1)=2*(2:Int)^i
    rw [Int.one_mul,Int.pow_succ,Int.mul_comm]
  have h : small.Guard 9 1 4 0 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have part : Pieces small.template 20 3 := by
    refine ⟨[8,10,12],by decide,?_⟩
    intro i lo hi ne
    change template i≠template (i-1) at ne
    simp
    unfold template at ne
    split at ne <;> split at ne <;> omega
  exact (small.certify (h:=2) (c:=3) (z:=1) (G:=9) (p:=1) (q:=4) fits
    (by decide) (by decide) g (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h (by decide) part (fun i h m => by change i<1 at m; omega)).2

#print axioms full
#print axioms checked
end Example
end Carrier
