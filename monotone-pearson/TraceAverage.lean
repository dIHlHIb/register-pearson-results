import PeakReport
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

abbrev Curve := Int → Int

def box (n : Nat) (p : Curve) (t : Int) := total n (fun i => p (t+i))
def band (h : Nat) (p : Curve) : Curve := fun t =>
  3*p t-p (t-h)-p (t+h)-p (t+h+h)

def offset : Nat → Nat
  | 0 => 0
  | j+1 => offset j+4^j

def layers (p : Curve) (t : Int) : Nat → Int
  | 0 => 0
  | j+1 => 4*layers p t j+box (4^j) (band (4^j) p) (t-offset j)

theorem join (m n : Nat) (p : Curve) (t : Int) :
    box (m+n) p t = box m p t+box n p (t+m) := by
  unfold box
  rw [splitSum]
  simp only [Int.natCast_add,Int.add_assoc]

theorem refine4 (h : Nat) (p : Curve) (t : Int) :
    box (h*4) p (t-h) + box h (band h p) t = 4*box h p t := by
  rw [show h*4=h+h+h+h by omega,join,join,join,
    show t-(h:Int)+(h+h+h:Nat)=t+h+h by omega,
    show t-(h:Int)+(h+h:Nat)=t+h by omega,Int.sub_add_cancel]
  unfold box
  rw [←Carrier.add,←Carrier.add,←Carrier.add,←Carrier.add,←PatternBound.left]
  apply congrSum
  intro i _
  unfold band
  rw [show t+(i:Int)-h=t-h+i by omega,show t+(i:Int)+h=t+h+i by omega,
      show t+h+(i:Int)+h=t+h+h+i by omega]
  omega

/-- Exact reconstruction of every sample after clearing powers of four. -/
theorem recover (p : Curve) (t : Int) (j : Nat) :
    layers p t j + box (4^j) p (t-offset j) = (4:Int)^j*p t := by
  induction j with
  | zero => simp [layers,box,total,offset]
  | succ j ih =>
    have h := refine4 (4^j) p (t-offset j)
    rw [layers,offset,Nat.pow_succ,Int.natCast_add,←Int.sub_sub,Int.pow_succ,
      Int.mul_comm _ 4,Int.mul_assoc,←ih]
    omega

def Modulus (h : Nat) (p : Curve) (w : Int) :=
  ∀ t d : Int, -(h:Int)≤d → d≤h → -w≤p (t+d)-p t ∧ p (t+d)-p t≤w

theorem bandBound (p : Curve) (w : Int) (h : Nat) (m : Modulus h p w) (t : Int) :
    -(4*w)≤band h p t ∧ band h p t≤4*w := by
  have a := m t (-h) (by omega) (by omega)
  have b := m t h (by omega) (by omega)
  have c := m (t+h) h (by omega) (by omega)
  rw [show t+-(h:Int)=t-h by omega] at a
  unfold band
  omega

def clamp (n : Nat) (t : Int) := min n t.toNat

theorem extend (n h : Nat) (p : Nat → Int) (w : Int)
    (ok : ∀ i j : Nat, i≤n → j≤n → i≤j+h → j≤i+h → -w≤p j-p i ∧ p j-p i≤w) :
    Modulus h (fun t => p (clamp n t)) w := by
  intro t d left right
  apply ok <;> unfold clamp <;> omega

#print axioms refine4
#print axioms recover
#print axioms bandBound
#print axioms extend
end TripleSearch.Trace
