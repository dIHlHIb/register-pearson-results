import BulkLedger
namespace TripleSearch

namespace Ledger
open CorrelationKernel BlockError Coherent MarginRaw

structure Field where
  size : Nat
  period : Nat
  mask : Nat
  deriving Repr

def Field.bit (b : Field) : Seq :=
  fun i => if b.mask.testBit i then 1 else 0

def Field.bits (b : Field) := loop b.period b.bit

structure Part where
  field : Field
  skip : Nat
  copies : Nat
  ramps : List Ramp
  deriving Repr

def Part.width (b : Part) := b.copies*b.field.period
def Part.tail (b : Part) := b.field.size-(b.skip+b.width)
def Part.ok (b : Part) : Bool :=
  decide (0<b.field.period ∧ (b.copies=0 ∨
    (length b.ramps=b.field.period ∧ b.skip+b.width+8≤b.field.size)))
def Part.tile (b : Part) := loop b.field.period (body b.ramps)
def Part.ys (b : Part) := pad b.skip (cat b.width b.tile zero)
def Part.bill (b : Part) :=
  if b.copies=0 then 0 else 1+(if b.field.period=1 then 1 else b.copies*b.ramps.length)

def text : List Field → Seq
  | [] => zero
  | b::bs => cat b.size b.bits (text bs)
def span : List Field → Nat
  | [] => 0
  | b::bs => b.size+span bs

def template : List Part → Seq
  | [] => zero
  | b::bs => cat b.field.size b.ys (template bs)

def bill : List Part → Nat
  | [] => 1
  | b::bs => b.bill+bill bs

theorem splice (m n t : Nat) (x y : Seq) :
    cat (m+n+t) (pad m (cat n x zero)) y=pad m (cat n x (pad t y)) := by
  funext i
  unfold pad cat
  by_cases h : i<m
  · simp [h,show i<m+n+t by omega]
  by_cases hn : i-m<n
  · simp [h,hn,show i<m+n+t by omega]
  by_cases ht : i-m-n<t
  · simp [h,hn,ht,show i<m+n+t by omega]
  simp only [if_neg h,if_neg hn,if_neg ht,if_neg (show ¬i<m+n+t by omega)]
  rw [show i-m-n-t=i-(m+n+t) by omega]

theorem inactive (b : Part) (hc : b.copies=0) : b.ys=zero := by
  funext i
  simp only [Part.ys,pad,cat,Part.width,hc,Nat.zero_mul,Nat.not_lt_zero,↓reduceIte]
  split <;> rfl

theorem templateAP (bs : List Part) (ok : bs.all Part.ok=true) (d : Nat) :
    AP (pad d (template bs)) (d+span (bs.map Part.field)) (bill bs) := by
  induction bs generalizing d with
  | nil =>
    rw [show pad d (template [])=zero by
      funext i; unfold pad cat; split <;> rfl]
    exact zeroAP d
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have good := of_decide_eq_true ok.1
    rw [template,List.map_cons,span,bill,Part.bill]
    by_cases h : b.copies=0
    · rw [if_pos h,Nat.zero_add,inactive b h]
      change AP (pad d (pad b.field.size (template bs))) _ _
      rw [addPad,←Nat.add_assoc]
      exact ih ok.2 _
    · have r : length b.ramps=b.field.period ∧ b.skip+b.width+8≤b.field.size :=
        good.2.resolve_left h
      have e : b.field.size=b.skip+b.width+b.tail := by unfold Part.tail; omega
      have first := bodyAP b.ramps
      rw [r.1] at first
      have active := loopBill b.copies first good.1
      rw [if_neg h,e,Part.ys,splice,addPad,padCat]
      have p := catAP (catAP (zeroAP (d+b.skip)) active) (ih ok.2 b.tail)
      simpa only [pad,Part.tile,Part.width,Nat.add_assoc] using p

theorem binary (bs : List Field) (i : Nat) : text bs i=0 ∨ text bs i=1 := by
  induction bs generalizing i with
  | nil => left; rfl
  | cons b bs ih =>
    rw [text,cat]
    split
    · unfold Field.bits loop Field.bit; split <;> simp
    · exact ih _

def Field.ones (b : Field) :=
  let p := b.period
  (((b.size/p:Nat):Int) * total p b.bit)+total (b.size%p) b.bit

theorem countOnes (b : Field) (h : 0<b.period) :
    total b.size b.bits=b.ones := by
  let p := b.period
  let n := b.size/p
  let r := b.size%p
  have e : b.size=n*p+r := by
    unfold n r; rw [Nat.mul_comm _ p,Nat.div_add_mod]
  conv => lhs; arg 1; rw [e]
  rw [splitSum]
  have f : total r (fun j => b.bits (n*p+j))=total r b.bit := by
    apply congrSum; intro i hi
    change b.bit ((n*p+i)%p)=_
    rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (Nat.lt_trans hi (Nat.mod_lt _ h))]
  rw [f,Field.bits,loopSum _ _ _ h]
  rfl

#print axioms splice
#print axioms inactive
#print axioms templateAP
#print axioms binary
#print axioms countOnes
end Ledger
end TripleSearch
