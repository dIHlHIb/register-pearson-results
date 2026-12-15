import BulkLayout
namespace TripleSearch

namespace Ledger
open CorrelationKernel BlockError Coherent MarginRaw

abbrev Op := Int → Int → Int

def Part.cell (b : Part) (f : Op) (i : Nat) : Seq :=
  fun j => f (b.field.bits (i+(b.skip+j))) (body b.ramps j)
def Part.score (b : Part) (f : Op) (i : Nat) : Int :=
  if b.copies=0 then 0 else
    (b.copies:Int)*total b.field.period (b.cell f i)

def score : List Part → Op → Nat → Int
  | [],_,_ => 0
  | b::bs,f,i => b.score f i+score bs f i

def ones : List Field → Int
  | [] => 0
  | b::bs => b.ones+ones bs

theorem zeros (n : Nat) (x : Seq) (h : ∀ i, i<n → x i=0) : total n x=0 := by
  rw [congrSum n x (fun _ => 0) h,Carrier.flat,Int.mul_zero]

theorem truncate (n m : Nat) (f : Seq) (v : n≤m)
    (h : ∀ i, n≤i → i<m → f i=0) : total m f=total n f := by
  have e := splitSum n (m-n) f
  rw [Nat.add_sub_of_le v,zeros (m-n) _ (by intro j hj; exact h _ (by omega) (by omega)),
      Int.add_zero] at e
  exact e

theorem blockScore (b : Part) (f : Op) (i : Nat) (x : Seq)
    (ok : b.ok=true) (low : i≤8) (blank : ∀ a, f a 0=0)
    (matchesBit : ∀ j, j<b.field.size → x j=b.field.bits j) :
    total b.field.size (fun j => f (x (i+j)) (b.ys j))=b.score f i := by
  by_cases h : b.copies=0
  · rw [Part.score,if_pos h,inactive b h]
    exact zeros _ _ (by intro j _; exact blank _)
  have good := of_decide_eq_true ok
  have size := (good.2.resolve_left h).2
  rw [Part.score,if_neg h,truncate (b.skip+b.width) _ _ (by omega)]
  · rw [splitSum,zeros b.skip _ (by
        intro j hj; simp only [Part.ys,pad,cat,if_pos hj,zero,blank]),Int.zero_add,
        ←loopSum _ _ _ good.1]
    apply congrSum; intro j hj
    have bit : x (i+(b.skip+j))=b.field.bits (i+(b.skip+j)) :=
      matchesBit _ (by omega)
    have val : b.ys (b.skip+j)=b.tile j := by
      simp only [Part.ys,pad,cat,if_neg (show ¬b.skip+j<b.skip by omega),
        show b.skip+j-b.skip=j by omega,if_pos hj]
    rw [val,bit]
    unfold Part.tile loop Part.cell Field.bits loop
    congr 2
    simp only [Nat.add_mod,Nat.mod_mod]
  · intro j hj _
    simp only [Part.ys,pad,cat,if_neg (show ¬j<b.skip by omega),
      if_neg (show ¬j-b.skip<b.width by omega),zero,blank]

theorem totals (bs : List Part) (f : Op) (i : Nat) (ok : bs.all Part.ok=true)
    (low : i≤8) (blank : ∀ a, f a 0=0) :
    total (span (bs.map Part.field)) (fun j =>
      f (text (bs.map Part.field) (i+j)) (template bs j))=score bs f i := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,span,template,splitSum,score]
    congr 1
    · rw [←blockScore b f i (text (b.field::bs.map Part.field)) ok.1 low blank
        (by intro j hj; simp [text,cat,hj])]
      apply congrSum; intro j hj; simp [cat,hj]
    · rw [←ih ok.2]
      apply congrSum; intro j _
      rw [show i+(b.field.size+j)=b.field.size+(i+j) by omega,text]
      simp only [cat,if_neg (show ¬b.field.size+(i+j)<b.field.size by omega),
        if_neg (show ¬b.field.size+j<b.field.size by omega),
        show b.field.size+(i+j)-b.field.size=i+j by omega,
        show b.field.size+j-b.field.size=j by omega]

theorem textSum (bs : List Part) (ok : bs.all Part.ok=true) :
    total (span (bs.map Part.field)) (text (bs.map Part.field))=ones (bs.map Part.field) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,span,text,totalCat,countOnes _ (of_decide_eq_true ok.1).1,ih ok.2,ones]

theorem past (bs : List Field) (i : Nat) (h : span bs≤i) : text bs i=0 := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rw [span] at h
    rw [text,cat,if_neg (by omega)]
    exact ih _ (by omega)

theorem shifted (bs : List Field) (i : Nat) (hi : i≤8)
    (lead : ∀ j, j<8 → text bs j=0) :
    total (span bs) (shift (text bs) i)=total (span bs) (text bs) := by
  have h := splitSum i (span bs) (text bs)
  rw [Nat.add_comm i,splitSum,zeros i _ (by intro j hj; exact past _ _ (by omega)),
    zeros i (text bs) (by intro j hj; exact lead _ (by omega)),Int.zero_add,Int.add_zero] at h
  exact h.symm

#print axioms zeros
#print axioms truncate
#print axioms blockScore
#print axioms totals
#print axioms textSum
#print axioms past
#print axioms shifted
end Ledger
end TripleSearch
