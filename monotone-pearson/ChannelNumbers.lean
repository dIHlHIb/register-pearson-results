import ChannelVertex
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def term (a b n j : Nat) := a^j*b^(n-j)*(factorial n/factorial j)

def seriesTotal (a b n : Nat) (js : List Nat) := (js.map (term a b n)).sum

def scale (b n : Nat) := b^n*factorial n

theorem margins :
    36*317*1000<913*25*500 ∧ 1287*25*500<36*447*1000 ∧
    1000*1046^2<392*1672^2 ∧ 500^2*25*500<2*317^2*36*447 := by decide

theorem expUpper :
    53*(seriesTotal 72 25 13 (List.range 14)+term 72 25 13 13)<947*scale 25 13 := by
  decide +kernel

theorem sinhUpper :
    1000*seriesTotal 913 1000 9 [1,3,5,7,9,9]<1046*scale 1000 9 := by decide +kernel

theorem sinhLower :
    1672*scale 1000 7<1000*seriesTotal 1287 1000 7 [1,3,5,7] := by decide +kernel

theorem expLower :
    1000*scale 2 4<608*seriesTotal 1 2 4 [0,1,2,3,4] := by decide +kernel

#print axioms margins
#print axioms expUpper
#print axioms sinhUpper
#print axioms sinhLower
#print axioms expLower
end TripleSearch.Frame
