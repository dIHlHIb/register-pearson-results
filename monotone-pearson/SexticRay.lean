import ConeCheck
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def sextic : Vec :=
  [5978599552511,-18465128233300,15575060737500,0,-2946800000000,0,250000000000]

theorem threeRays :
    acceptable (transform 100 100 0 73 sextic)=true ∧
    acceptable (transform 100 100 73 214 sextic)=true ∧
    acceptable (transform 100 0 214 1 sextic)=true := by decide +kernel

theorem scaleForm (p : Vec) (x y k : Int) :
    form p (k*x) (k*y)=k^(p.length-1)*form p x y := by
  induction p with
  | nil => simp [form]
  | cons a p ih =>
    cases p with
    | nil => simp [form]
    | cons b p =>
      rw [form,ih,timesPow]
      conv => rhs; arg 2; rw [form]
      simp only [List.length_cons,Nat.add_sub_cancel,Int.mul_add]
      congr 1
      · ac_rfl
      · rw [Int.pow_succ];ac_rfl

theorem removeScale (p : Vec) (x y k : Int) (d : 0<k)
    (l : 0≤form p (k*x) (k*y)) : 0≤form p x y := by
  rw [scaleForm] at l
  exact Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) (Int.pow_pos d)

theorem sexticPositive (x y : Int) (a : 0≤x) (b : 0≤y) :
    0≤form sextic x y := by
  obtain ⟨p,q,r⟩ := threeRays
  by_cases u : 100*y≤73*x
  · have t := pass p (73*x-100*y) (100*y) (by omega) (by omega)
    rw [changeEq,show 100*(73*x-100*y)+100*(100*y)=7300*x by omega,
      show 0*(73*x-100*y)+73*(100*y)=7300*y by omega] at t
    exact removeScale _ _ _ _ (by decide) t
  by_cases v : 100*y≤214*x
  · have t := pass q (214*x-100*y) (100*y-73*x) (by omega) (by omega)
    rw [changeEq,show 100*(214*x-100*y)+100*(100*y-73*x)=14100*x by omega,
      show 73*(214*x-100*y)+214*(100*y-73*x)=14100*y by omega] at t
    exact removeScale _ _ _ _ (by decide) t
  have t := pass r x (100*y-214*x) a (by omega)
  rw [changeEq,show 100*x+0*(100*y-214*x)=100*x by omega,
    show 214*x+1*(100*y-214*x)=100*y by omega] at t
  exact removeScale _ _ _ _ (by decide) t

#print axioms threeRays
#print axioms sexticPositive
end TripleSearch.Frame
