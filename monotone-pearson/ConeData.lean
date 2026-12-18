import ConeCheck
import MotifData
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def expandCos : Vec → Vec → Vec → Vec
  | [],_,_ => []
  | a::p,u,v => add (mul a u) (expandCos p v (add (0::mul 2 v) (mul (-1) u)))

def cosines (w : Vec) : Vec := expandCos w [1] [0,1]

structure Spectrum where
  coeff : Vec
  squared : Bool
  num : Int
  den : Int
  last : Nat

def contrast : Spectrum :=
  ⟨[3426,2124,617,811,488,290,463,287,145,268,217,106,149,156,110,91,52,41,78,64,17],
    true,8,3,42⟩

def adjacent : Spectrum :=
  ⟨[5379,2822,89,751,240,0,336,99,0,176,107],false,247,100,45⟩

def Spectrum.q (s : Spectrum) :=
  let t := cosines (s.coeff.sum::mul (-1) s.coeff)
  if s.squared then convolution t t else t

def Spectrum.mass (s : Spectrum) :=
  if s.squared then s.coeff.sum*s.coeff.sum else s.coeff.sum

def Spectrum.tailTest (s : Spectrum) : Vec :=
  add [9*s.mass,-9*s.mass] (mul (-1) s.q)

def Spectrum.test (s : Spectrum) (v : Vec) : Vec :=
  let e := (v.map fun z => z*z).sum
  add [s.num*e*s.mass] (mul (-s.den) (convolution s.q (cosines (auto v))))

def centeredLine (m : Nat) := (List.range m).map fun (j : Nat) => 2*(j:Int)+1-m

def tests (s : Spectrum) : List Vec :=
  s.tailTest :: (((List.range s.last).map (fun m => s.test (List.replicate (m+1) 1))) ++
      (List.range (s.last-1)).map (fun m => s.test (centeredLine (m+2))))

def testAll (s : Spectrum) := (tests s).all intervalCheck

theorem accepted {s : Spectrum} (h : testAll s=true) (p : Vec) (w : p∈tests s)
    (u v : Int) (a : -v≤u) (b : u≤v) : 0≤form p v u :=
  intervalSound (List.all_eq_true.mp h p w) u v a b

def tailConstants (s : Spectrum) :=
  let m := (s.last:Int)+1
  18*25*s.den≤4*m*s.num ∧ 18*3*49*m*s.den≤25*(m*m-1)*s.num

theorem boundaryCases : tailConstants contrast ∧ tailConstants adjacent := by
  unfold tailConstants;decide

#print axioms accepted
#print axioms boundaryCases
end TripleSearch.Frame
