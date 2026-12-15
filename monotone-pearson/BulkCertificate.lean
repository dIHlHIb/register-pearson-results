import BulkTotals
namespace TripleSearch

namespace Ledger
open CorrelationKernel BlockError Coherent MarginRaw

def W : Nat := 402686738432
def G : Nat := 4096
def budget : Nat := 20000
def half : Int := 201343369216
def variance : Int := (W:Int)*half-half*half

def sample (_ y : Int) := y
def norm (_ y : Int) := y*y
def cross (x y : Int) := x*y

/-- A signed decision and the square of the margin, at threshold zero.
C and E are the actual covariance and product of covariance numerators. -/
def output (C E : Int) (bit : Bool) : Prop :=
  0<E ∧ E≤G*G*(C*C) ∧ MarginGap.test 0 1 E (6*C)=bit

def check (bs : List Part) (v : Nat) : Bool :=
  let E := variance*((W:Int)*score bs norm 0)
  bs.all Part.ok && decide (bill bs≤budget) &&
  decide (score bs sample 0=0) && decide (0<E) &&
  (List.range 9).all (fun i =>
    let C := (W:Int)*score bs cross i
    decide (E≤G*G*(C*C)) && (MarginGap.test 0 1 E (6*C)==v.testBit i))

def Input (x : Seq) : Prop :=
  (∀ j, x j=0 ∨ x j=1) ∧
  (∀ i, i≤8 → cov W (shift x i) (shift x i)=variance)

def Realizes (x : Seq) (v : Nat) : Prop :=
  ∃ (y : Seq) (k : Nat), AP y W k ∧ k≤budget ∧ total W y=0 ∧
    ∀ i, i≤8 → output (cov W (shift x i) y) (energy x y W i) (v.testBit i)

def Layout (fs : List Field) : Prop :=
  span fs=W ∧ ones fs=half ∧ ∀ j, j<8 → text fs j=0

theorem certify (fs : List Field) (layout : Layout fs)
    (bs : List Part) (v : Nat) (same : bs.map Part.field=fs)
    (good : check bs v=true) : Input (text fs) ∧ Realizes (text fs) v := by
  unfold check at good
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at good
  obtain ⟨⟨⟨⟨ok,size⟩,center⟩,pos⟩,bits⟩ := good
  have valid := List.all_eq_true.mpr ok
  obtain ⟨width,count,lead⟩ := layout
  have tx := textSum bs valid
  rw [same,width,count] at tx
  have vars (i : Nat) (hi : i≤8) : cov W (shift (text fs) i) (shift (text fs) i)=variance := by
    have h := shifted fs i hi lead
    rw [width,tx] at h
    have sq : total W (fun j => shift (text fs) i j*shift (text fs) i j)=
        total W (shift (text fs) i) := by
      apply congrSum; intro j _
      unfold shift
      rcases binary fs (i+j) with e|e <;> simp [e]
    rw [cov,sq,h]; rfl
  refine ⟨⟨binary fs,vars⟩,template bs,bill bs,?_,size,?_⟩
  · have ap := templateAP bs valid 0
    rw [same,width,Nat.zero_add,show pad 0 (template bs)=template bs by
      funext i; simp [pad,cat]] at ap
    exact ap
  have s := totals bs sample 0 valid (by decide) (by intro; rfl)
  rw [same,width,center] at s
  have sum : total W (template bs)=0 := s
  refine ⟨sum,?_⟩
  intro i hi
  have t := totals bs norm 0 valid (by decide) (by intro; rfl)
  have c := totals bs cross i valid hi (fun a => Int.mul_zero a)
  rw [same,width] at t c
  have ycov : cov W (template bs) (template bs)=W*score bs norm 0 := by
    unfold norm at t
    rw [cov,sum,Int.mul_zero,Int.sub_zero,t]
    rfl
  have xcov : cov W (shift (text fs) i) (template bs)=W*score bs cross i := by
    unfold cross at c
    rw [cov,sum,Int.mul_zero,Int.sub_zero,show
      total W (fun j => shift (text fs) i j*template bs j)=score bs cross i from c]
  rw [energy,vars i hi,ycov,xcov]
  exact ⟨pos,bits i (by omega)⟩

#print axioms certify
end Ledger
end TripleSearch
