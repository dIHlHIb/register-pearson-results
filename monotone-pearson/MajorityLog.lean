import MajorityMass
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Integer outward enclosures in trillionths of a nat. -/
def accuracy : Nat := 10^12

def lowerSeries (x y : Nat) :=
  ((List.range 16).map fun i =>
    (2*accuracy*(x-y)^(2*i+1))/((2*i+1)*(x+y)^(2*i+1))).sum

def logBase : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => if x<2 then 0 else 1+logBase k (x/2)

def logLo (x : Nat) :=
  let n := logBase 128 x
  n*lowerSeries 2 1+lowerSeries x (2^n)

def logHi (x : Nat) := logLo x+17*(logBase 128 x+1)

def entropyLo (v : List Nat) :=
  logLo v.sum - (((v.map fun a => a*logHi a).sum+v.sum-1)/v.sum)

def entropyHi (v : List Nat) :=
  logHi v.sum - ((v.map fun a => a*logLo a).sum/v.sum)

def noiseLo :=
  ((List.range 128).map fun i => entropyLo [flips i,1000-flips i]).sum/128

def fiveCheck :=
  let a := frequencies 9
  let b := frequencies 10
  let c := entropyHi b-entropyLo a-noiseLo
  decide (a.sum=64*2000^9 ∧ b.sum=64*2000^10 ∧ 1000*c<575*lowerSeries 2 1)

/-- Six majority signs after the two exposed input bits. -/
def pattern (w : Nat) :=
  (List.range 6).foldl (fun a i => 2*a+(majority 3 (w/2^i)).toNat) (w%4)

def group3 (w : Nat) := 2*pattern w+(majority 3 (w/64)).toNat

def threeCheck :=
  let v := (List.range 512).map group3
  let g := (List.range 256).map fun i => [v.count (2*i),v.count (2*i+1)]
  let cost := (g.map fun u => u.sum*entropyLo u).sum
  decide ((g.map List.sum).sum=512 ∧ 1000*cost>761*512*(lowerSeries 2 1+17))

theorem tailPrice : 3*accuracy<3^33 := by decide

set_option maxRecDepth 6000 in
theorem entropicRates :
    1000*(lowerSeries 2 1-entropyHi [173,1827])>575*(lowerSeries 2 1+17) ∧
    1000*((lowerSeries 2 1+17)-entropyLo [158,1842]+entropyHi [23,977])<760*lowerSeries 2 1 ∧
    3*842*accuracy-1000*((lowerSeries 2 1+17)-entropyLo [158,1842])>2109*accuracy := by
  decide +kernel

#print axioms tailPrice
#print axioms entropicRates
end TripleSearch.Frame
