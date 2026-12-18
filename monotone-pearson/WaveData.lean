import WaveCut
namespace TripleSearch.Frame.Wave
open CorrelationKernel

def M : Nat := 96
def P : Nat := 16
def K : Nat := 1024
def Q : Int := 1000000
def R : Int := 100000000
def den := 4*K

def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1:Int)*fac n

/-- Clear a common denominator for the degree-16 cosine polynomial. -/
def sample (den i : Nat) : Int :=
  let a := (i:Int)*3141592653
  let d := (den:Int)*1000000000
  let s := ((List.range 9).map fun j =>
    (-1:Int)^j*a^(2*j)*d^(16-2*j)*(fac 16/fac (2*j))).sum
  Q*s/(d^16*fac 16)

def cosines : Array Int := Id.run do
  let tab := ((List.range (den/2+1)).map (sample den)).toArray
  let mut ans := #[]
  for j in [:2*den] do
    let i := min j (2*den-j)
    ans := ans.push (if i≤den/2 then tab[i]! else -tab[den-i]!)
  return ans

def inputs (c : Array Int) (k p : Nat) :=
  ((List.range M).map (fun i =>
    c[((2*k+1)*(2*i+1+2*den-M)+p*(den/P))%(2*den)]!)).toArray

def propose (v : Array Int) (cap : Nat) (price : Int) : List Nat := Id.run do
  let mut costs : Array Int := #[0]
  let mut cuts : Array (List Nat) := #[[]]
  for j in [1:M+1] do
    let mut best : Int := 0
    let mut winner := []
    let mut s : Int := 0
    let mut r : Int := 0
    for m in [1:min j cap + 1] do
      let i := j-m
      let x := v[i]!
      r := r+s-((m:Int)-1)*x
      s := s+x
      let val := costs[i]!+profit m s r-price
      if m==1 || val>best then
        best := val
        winner := m::cuts[i]!
    costs := costs.push best
    cuts := cuts.push winner
  return cuts[M]!.reverse

def inspect (v : Array Int) (l : List Nat) : Option (Int × Nat) :=
  if l.sum=M ∧ ∀ m∈l, 0<m then
    some (score (fun i => v[i]?.getD 0) 0 l, l.length)
  else none

theorem inspected {v : Array Int} {l : List Nat} {e : Int} {k : Nat}
    (h : inspect v l=some (e,k)) : Plan (fun i => v[i]?.getD 0) 0 M k e := by
  unfold inspect at h
  split at h
  · rename_i w
    have good := sound (fun i => v[i]?.getD 0) 0 l w.2
    rw [w.1] at good
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    rw [←h.1,←h.2];exact good
  · contradiction

def bill (n : Nat) : Option Int := do
  let table := cosines
  let mut price := (M:Int)*Q*Q/2
  let mut cost : Int := 0
  for k in [:n] do
    let cap := min M (max 8 (4*K/(k+1)))
    let mut g : Int := 0
    let mut s : Int := 0
    for p in [:P] do
      let v := inputs table k p
      let (e,m) ← inspect v (propose v cap price)
      g := g+e
      s := s+m
    if 1000*g<251*(P:Int)*M*Q*Q || s≤0 then return ← none
    cost := cost+(R*s*Q*Q+g-1)/g
    price := g/s
  return cost

#print axioms inspected
end TripleSearch.Frame.Wave
