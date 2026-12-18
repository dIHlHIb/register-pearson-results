import MotifData
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def bilinear (d : List Motif) (f g : Seq) (n : Nat) :=
  (d.map (fun r => r.weight*Universal.inner (tapSum r.coeff f) (tapSum r.coeff g) n)).sum

theorem representationK (d : List Motif) {n : Nat} {f g : Seq}
    (u : PeriodicAt n f) (v : PeriodicAt n g) :
    kernel (gram d) f g n=2*bilinear d f g n := by
  induction d with
  | nil => simp [gram,kernel,zero,tapSum,Carrier.flat,bilinear]
  | cons r d ih =>
    rw [gram,sumK,scaleK,autoEq _ u v,ih]
    unfold bilinear
    rw [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_left_comm r.weight 2]

theorem reconstruct {d : List Motif} {D P Z : Int} {n : Nat} {f g : Seq}
    (cert : valid d D P Z) (u : PeriodicAt n f) (v : PeriodicAt n g) :
    bilinear d f g n=D*Universal.inner f g n := by
  obtain ⟨_,a,b,_⟩ := cert
  have p : Identity (gram d) D := by
    revert a b
    cases gram d with
    | nil => simp
    | cons h s =>
      intro a b
      change some h=some D at a;rw [Option.some.inj a]
      exact ⟨_,rfl,b⟩
  have := delta _ _ p f g n
  rw [representationK _ u v] at this
  omega

theorem height (c : Vec) (b : Seq) (s : signs b) (i : Nat) :
    mag (tapSum c b i)≤(c.map mag).sum := by
  induction c generalizing i with
  | nil => simp [mag,tapSum,zero]
  | cons a x ih =>
    simp only [tapSum,List.map_cons,List.sum_cons]
    have p := ih (i+1)
    rcases s i with h|h <;> rw [h] <;>
      simp only [Int.mul_neg,Int.mul_one] <;>
      unfold mag at * <;> split at p <;> split <;> split <;> omega

theorem banks {d : List Motif} {D P Z : Int} {n : Nat} {f g : Seq}
    (cert : valid d D P Z) (u : PeriodicAt n f) (v : PeriodicAt n g)
    (s : signs g) (b : ∀ i, i<n → f i*g i=mag (f i)) :
    bilinear d f g n=D*area f n ∧ bilinear d g g n=D*n ∧
    ∀ r∈d, AP (values r.lines.flatten) r.lines.flatten.length r.lines.length ∧
      ∀ i, mag (tapSum r.coeff g i)≤r.ceiling := by
  rw [reconstruct cert u v,reconstruct cert v v]
  have a : Universal.inner f g n=area f n := by apply congrSum;exact b
  have h : Universal.inner g g n=(n:Int) := signedEnergy g s n
  rw [a,h]
  refine ⟨rfl,rfl,?_⟩
  intro r t
  exact ⟨validLines _ (fun a m => ((cert.1 r t).2.2.2.2 a m).2),height _ g s⟩


#print axioms reconstruct
#print axioms banks
end TripleSearch.Frame
