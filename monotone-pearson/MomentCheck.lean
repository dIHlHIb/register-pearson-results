import MomentNewton
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def scan : Nat → Vec → Bool
  | 0,_ => true
  | n+1,p => decide (0≤p.headD 0) && scan n (differences p)

theorem scanBase (f : Seq) (k n : Nat) (l : k≤n)
    (ok : scan k (samples f n)=true) : ∀ j, j<k → 0≤iterated j f 0 := by
  induction k generalizing f n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan,Bool.and_eq_true,decide_eq_true_eq,increments] at ok
      intro j t
      cases j with
      | zero =>
        have q := ok.1
        unfold samples at q
        rw [List.range_succ_eq_map,List.map_cons] at q
        exact q
      | succ j => exact ih _ _ (Nat.le_of_succ_le_succ l) ok.2 j (by omega)

def aggregate (n : Nat) (f : Nat → Vec) :=
  (List.range n).foldl (fun l i => add l (f i)) ([] : Vec)

def nums (d : Nat) := (List.range d).foldl (fun k u =>
  k++[1-((List.range u).map fun i =>
    (binom (2*u+1) (2*i+1):Int)*values k (i+1)).sum]) ([0] : Vec)

def signMoments (n d : Nat) :=
  let k := nums d
  let coord := (List.range (d+1)).map (fun i => ((centeredLine n).map (fun v => v^(2*i))).sum)
  let cs := (List.range (d+1)).map (fun j =>
    (List.range (j+1)).map fun i => values k j*binom (2*j) (2*i)*values coord i)
  (List.range d).foldl (fun prior u =>
    prior++[aggregate (u+1) (fun i =>
      mul (binom (2*u+1) (2*i+1))
        (convolution (prior[u-i]?.getD []) (cs[i+1]?.getD [])))]) ([[1]] : List Vec)

def diffPoly (n : Nat) :=
  let m := signMoments n 13
  let s := m[1]?.getD []
  let p := (List.range 13).foldl (fun t _ => convolution (t.headD []) s::t) ([[1]] : List Vec)
  add (mul (827*denominator) (p.headD []))
    (aggregate 14 (fun j => mul (-1000*values coefficients j)
      (convolution (m[j]?.getD []) (p[j]?.getD []))))

def momentPass :=
  let tab := (List.range 40).map (fun i => diffPoly (i+20))
  (List.range 14).all fun j => scan (14+2*j) (tab.map fun p => values p j)

theorem allLengths (h : momentPass=true) (j : Nat) (p : j<14)
    (degree : ∀ i, iterated (14+2*j) (fun n => values (diffPoly (n+20)) j) i=0)
    (n : Nat) : 0≤values (diffPoly (n+20)) j := by
  have z := List.all_eq_true.mp h j (List.mem_range.mpr p)
  simp only [List.map_map,Function.comp_def] at z
  exact extrapolate _ _ (scanBase _ _ 40 (by omega) z) degree n


#print axioms scanBase
#print axioms allLengths
end TripleSearch.Frame
