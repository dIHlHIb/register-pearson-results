import FrameBlocks
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def leg (i : Nat) (x : Seq) : Seq :=
  if i<2 then entry i (plus x)
  else if i<4 then entry (i-2) (minus x)
  else skipDiff x

def cap (i : Nat) : Int := if i<4 then 4 else 2

theorem splitParity (n : Nat) (x y : Seq) :
    Universal.inner (entry 0 x) (entry 0 y) n +
    Universal.inner (entry 1 x) (entry 1 y) n = Universal.inner x y n := by
  unfold Universal.inner
  rw [←Carrier.add]
  apply congrSum;intro i _
  rcases show i%2=0 ∨ i%2=1 by omega with p|p <;> simp [entry,p]

theorem resolution {f g : Seq} {n : Nat} (h : PeriodicAt n f) (k : PeriodicAt n g) :
    total 6 (fun i => Universal.inner (leg i f) (leg i g) n)=16*Universal.inner f g n := by
  have a := splitParity n (plus f) (plus g)
  have b := splitParity n (minus f) (minus g)
  have c := identity h k
  simp only [total,leg,show (0:Nat)<2 by decide,show (1:Nat)<2 by decide,
    Nat.reduceSub,Nat.reduceLT, if_true,if_false]
  omega

theorem analysis {f g : Seq} {n : Nat} (h : PeriodicAt n f) (k : PeriodicAt n g)
    (s : signs g) (b : ∀ i, i<n → f i*g i=mag (f i)) :
    total 6 (fun i => Universal.inner (leg i f) (leg i g) n)=16*area f n ∧
    total 6 (fun i => energy (leg i g) n)=16*(n:Int) ∧
    (∀ i j, mag (leg i g j)≤cap i) ∧ total 6 (fun i => cap i*cap i)=72 := by
  refine ⟨?_,?_,?_,by decide⟩
  · rw [resolution h k]
    congr 1;apply congrSum;exact b
  · have c := resolution k k
    rw [←signedEnergy g s n];exact c
  intro i j
  have := s j;have := s (j+1);have := s (j+2)
  unfold leg cap
  split
  · unfold entry plus;split <;> unfold mag <;> split <;> first | omega | (split <;> omega)
  split
  · unfold entry minus;split <;> unfold mag <;> split <;> first | omega | (split <;> omega)
  unfold skipDiff mag;split <;> first | omega | (split <;> omega)


#print axioms analysis
end TripleSearch.Frame
