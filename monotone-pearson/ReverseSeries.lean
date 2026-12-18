import ReverseChannel
import ChannelNumbers
import SexticRay
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def binom (n k : Nat) := factorial n/(factorial k*factorial (n-k))
def coeffTerm (j k : Nat) :=
  binom j k*14^(j-k)*25^(21-(j-k))*(factorial 42/(2*j*(2*j-1)))

def coefficient (k m : Nat) :=
  ((List.range (m+1-k)).map (fun i => coeffTerm (i+k) k)).sum

theorem evenTerms :
    22*(25^21*factorial 42)<100*coefficient 4 15 ∧
    47*(25^21*factorial 42)<100*coefficient 6 21 := by decide +kernel

def fourthGap : Vec := [1038720000,134012928,-24779264,505344,-3008]

theorem quarticCertificate : acceptable (transform 1 1 0 11 fourthGap)=true := by
  decide +kernel

theorem quarticGap (x y : Int) (p : 0≤x) (q : x≤11*y) :
    0≤form fourthGap y x := by
  have h := pass quarticCertificate (11*y-x) x (by omega) p
  rw [changeEq,show 1*(11*y-x)+1*x=11*y by omega,show 0*(11*y-x)+11*x=11*x by omega] at h
  exact removeScale _ _ _ _ (by decide) h

def seriesMass (a b n : Nat) :=
  ((List.range n).map (fun i => a^(2*i+1)*b^(2*n-2*i-1)*(factorial (2*n)/(2*i+1)))).sum

theorem rootSigns :
    3^3*4^(40-1)*factorial 40 < (4^2-3^2)*seriesMass 3 4 20 ∧
    (125^2-94^2)*seriesMass 94 125 20*41+94^41*125*factorial 40 <
      94^3*125^(40-1)*factorial 40*41 := by decide +kernel

#print axioms evenTerms
#print axioms quarticCertificate
#print axioms quarticGap
#print axioms rootSigns
end TripleSearch.Frame
