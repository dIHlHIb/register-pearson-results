import PhaseLeg
import ConeData
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace Phase
open Wave

def weights : Vec := [321915,187968,61014,79072,15540,59215,2000,37784,15681,16860,10722,
           23547,5066,10276,14962,10490,4711,11821,5899,10427,6696,4031,4100,11383,
           4682,3279,5009,5085,3861,5925,2045,3306,3277,3817,2598,5041,918,803,
           2304,2770,1852,2150,1363,1522,1205,318,0,2173,1049,919,0,511,216,822]

def spectrum : Spectrum := ⟨weights,true,1999,1000,640⟩
def band := add [22*spectrum.mass,-22*spectrum.mass] (mul (-1) spectrum.q)
def N : Nat := 8192
def last : Nat := 640
def cap : Int := 1550000
def limit : Int := 1999000

theorem tailPrice : weights.length=54 ∧ weights.sum>0 ∧ (∀ w∈weights, 0≤w) ∧
    5*((last:Int)+108)^2*22^2≤8*(7*(N:Int))^2 ∧
    44*25*Q ≤ 4*((last:Int)+1)*(limit-cap) ∧
    44*3*49*((last:Int)+1)*Q ≤ 25*(((last:Int)+1)^2-1)*(limit-cap) ∧
    limit+cap < 4*Q := by decide +kernel

def waveTable : Array Int := Id.run do
  let tab := ((List.range (N/2+1)).map (Wave.sample N)).toArray
  let mut ans := #[]
  for j in [:2*N] do
    let i := min j (2*N-j)
    ans := ans.push (if i≤N/2 then tab[i]! else -tab[N-i]!)
  return ans

def ceilRatio (a b : Int) := -((-a)/b)

def node (c : Array Int) (k : Nat) : Int :=
  let x := ((weights.zipIdx 1).map fun (w,i) => w*(Q+2-c[k*i%(2*N)]!)).sum
  ceilRatio (x*x) (weights.sum*weights.sum*Q)

def reserve (m : Int) :=
  let d := m+108
  let e := 7*(N:Int)
  let err := ceilRatio ((5*d*d+2*m*m)*484*Q) (8*e*e)
  (limit-4-err)*Q

def costs := ((List.range (last+1)).map fun (m : Nat) => reserve m).toArray

def fit (c : Array Int) (k : Nat) : Int × Int := Id.run do
  let q := node c k
  let mut lo := -cap
  let mut hi := cap
  let mut u : Int := 0
  let mut v : Int := 0
  let mut z : Int := 0
  for i in [1:last+1] do
    let m := (i:Int)
    let idx := (i*k)%(2*N)
    let s := c[(N/2+2*N-idx)%(2*N)]!
    let x := c[idx]!
    let a := m*Q+2*(m*u-v)
    let d := m*(m*m-1)
    let b := d*Q+2*(d*u+(1-3*m*m)*v+2*z)
    let left := costs[i]!-q*(ceilRatio a m+2*m)
    let right := if i==1 then costs[i]! else costs[i]!-q*(ceilRatio b d+2*m)
    if s>0 then
      lo := max lo (-(left/s))
      hi := min hi (right/s)
    else if s<0 then
      lo := max lo (-(right/(-s)))
      hi := min hi (left/(-s))
    else if left<0 || right<0 then
      return (1,0)
    u := u+x
    v := v+m*x
    z := z+m*m*m*x
  return (lo,hi)

def minGap (n : Nat) : Int := Id.run do
  let t := waveTable
  let mut prev := fit t 0
  let mut bound := 2*cap
  for k in [1:n+1] do
    let cur := fit t k
    bound := min bound (min prev.2 cur.2 - max prev.1 cur.1)
    prev := cur
  return bound

end Phase

#print axioms Phase.tailPrice
end TripleSearch.Frame
