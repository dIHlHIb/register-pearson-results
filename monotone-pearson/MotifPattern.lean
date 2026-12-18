import MotifShift
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {x : Seq} {v : Vec} {n t : Nat}

def Lone (x : Seq) (t : Nat) := ∀ i, ∃ j, j<t ∧ (x (i+j)=1 ∨ x (i+j)= -1) ∧
  ∀ k, k<t → k≠j → x (i+k)=0

theorem zeroBlock (v : Vec) (i : Nat) (z : ∀ k, k<v.length → x (i+k)=0) :
    tapSum v x i=0 := by
  induction v generalizing i with
  | nil => rfl
  | cons a u ih =>
    have l := z 0 (by simp)
    simp only [Nat.add_zero] at l
    simp only [tapSum,l,Int.mul_zero,Int.zero_add]
    apply ih;intro k p
    rw [show i+1+k=i+(k+1) by omega];exact z _ (by simp [p])

theorem active (v : Vec) (p : ∀ a∈v, a=1 ∨ a= -1) (i j : Nat)
    (l : j<v.length) (b : x (i+j)=1 ∨ x (i+j)= -1)
    (z : ∀ k, k<v.length → k≠j → x (i+k)=0) :
    tapSum v x i=1 ∨ tapSum v x i= -1 := by
  induction v generalizing i j with
  | nil => contradiction
  | cons a u ih =>
    cases j with
    | zero =>
      have y : tapSum u x (i+1)=0 := by
        apply zeroBlock;intro k t
        rw [show i+1+k=i+(k+1) by omega];exact z _ (by simp [t]) (by omega)
      simp only [Nat.add_zero] at b
      rcases p a (by simp) with w|w <;> rcases b with e|e <;> simp [tapSum,w,e,y]
    | succ j =>
      have y := z 0 (by simp) (by omega)
      rw [Nat.add_zero] at y
      simp only [tapSum,y,Int.mul_zero,Int.zero_add]
      apply ih (fun _ v => p _ (by simp [v])) _ j (by simpa using l)
      · rwa [show i+1+j=i+(j+1) by omega]
      intro k t r;rw [show i+1+k=i+(k+1) by omega]
      exact z _ (by simp [t]) (by omega)

theorem realizeMotif (r : Motif) (u : r.genuine) {f : Seq}
    (a : PeriodicAt n f) (w : PeriodicAt n x) (p : Lone x r.bits.length) :
    let d := r.lines.flatten.length-1+(r.bits.length-1)
    let z := tapSum r.bits.reverse x
    signs z ∧ Universal.inner f (tapSum r.lines.flatten z) n =
      Universal.inner (tapSum r.coeff f) (shift x d) n := by
  intro d z
  constructor
  · intro i
    obtain ⟨j,l,y,b⟩ := p i
    apply active _ (fun a k => u.2.2.1 _ (by simpa using k)) i j
    · simpa
    · exact y
    intro k t;exact b k (by simpa using t)
  unfold z
  rw [adjointList _ a (cyclicTap w _),shiftTap,adjointList _ (cyclicTap a _) (rotated w _),
      move,List.reverse_reverse,List.length_reverse,Motif.coeff,cascade]


#print axioms realizeMotif
end TripleSearch.Frame
