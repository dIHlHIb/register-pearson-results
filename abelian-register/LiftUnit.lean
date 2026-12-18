import LiftSwap
import LocalChoice
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

variable {r : Int}

theorem unitLift (h : a%2=1) (k : Nat) : ∃ r t : Int, a*r=1+2^k*t := by
  induction k with
  | zero => exact ⟨0,-1,by simp⟩
  | succ k ih =>
    obtain ⟨r,t,e⟩ := ih
    by_cases l : 2 ∣ t
    · obtain ⟨b,rfl⟩ := l
      exact ⟨r,b,by rw [Int.pow_succ,Int.mul_assoc,e]⟩
    refine ⟨r+2^k,(t+a)/2,?_⟩
    rw [Int.mul_add,e,Int.mul_comm a (2^k),Int.pow_succ,Int.mul_assoc,
      show 2*((t+a)/2)=t+a by omega,Int.mul_add,Int.add_assoc]

theorem unitWide (h : a%2=1) (dec : TightFit Q s) : ∃ r : Int, (a*r)%(16*(Q:Int))=1 := by
  obtain ⟨n,t⟩ := dec.dim
  obtain ⟨r,z,e⟩ := unitLift h (n+4)
  rw [wideInt t 4] at e
  change a*r=1+16*(Q:Int)*z at e
  exact ⟨r,by rw [e,Int.add_mul_emod_self_left];exact Int.emod_eq_of_lt (by decide) (by have := dec.big;omega)⟩

theorem undoWide (h : (a*r)%(16*(Q:Int))=1) (x : Int) : a*(r*x%(16*(Q:Int)))%(16*(Q:Int))=x%(16*(Q:Int)) := by
  rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod,←Int.mul_assoc,
      Int.mul_emod (a*r),h,Int.one_mul,Int.emod_emod]

theorem TightFit.scale (h : TightFit Q s) (e : (a*r)%(16*(Q:Int))=1) :
    TightFit Q (s.map (scaleTable r)) := by
  obtain ⟨w,b,n,dec,ok⟩ := h
  refine ⟨w,b,by simpa using n,fun y b => dec (a*y%(16*(Q:Int))) b,?_⟩
  intro x d b p
  obtain ⟨l,q,rfl⟩ := scaleBack p
  dsimp only
  rw [undoWide e]
  exact ok _ _ _ q

structure Calibrated (Q : Nat) (s : List Row) : Prop extends TightFit Q s where
  law : ∀ i : Duo, Present s i → i.step%(16*(Q:Int))=8

theorem Calibrated.perm (h : Calibrated Q s) (e : t.Perm s) : Calibrated Q t :=
  ⟨h.toTightFit.reorder e, fun i u => h.law i (u.trans ⟨[],by simpa using e⟩)⟩

theorem wideCalibrate (h : TightFit Q s) : ∃ r a : Int, (a*r)%(16*(Q:Int))=1 ∧ Calibrated Q (s.map (scaleTable r)) := by
  obtain ⟨p,n,_,w⟩ := h.get (Within.refl s) 1 (by have := h.size;have := h.big;omega)
  cases p with
  | nil => contradiction
  | cons i p =>
    have a : Present s i := Within.trans (s:=[i.left,i.right]) (t:=pack (i::p))
      ⟨pack p,List.Perm.refl _⟩ w
    obtain ⟨t,e⟩ := show ∃ t : Int, i.step+0=8*(2*t+1) from by
      obtain ⟨u,f⟩ := a
      exact liftPairs (k:=0) (p:=[i]) (t:=u) (h.reorder f) rfl
    let u := i.step/8
    have factor : i.step=8*u := by unfold u;omega
    obtain ⟨r,e⟩ := unitWide (a:=u) (by omega) h
    have scaled := h.scale e
    let j : Duo := ⟨scaleTable r i.left,scaleTable r i.right,r*i.step,i.move.scale r,
      by rw [factor,Int.mul_left_comm];exact ⟨_,rfl⟩⟩
    have t := InsideScale r a j rfl rfl
    have q : j.step%(16*(Q:Int))=8 := by
      change (r*i.step)%(16*(Q:Int))=8
      rw [factor,Int.mul_left_comm,Int.mul_comm r u]
      rw [Int.mul_emod,e,Int.mul_one,Int.emod_emod]
      exact Int.emod_eq_of_lt (by decide) (by have := h.big;omega)
    exact ⟨r,u,e,scaled,fun l k => (wideStep scaled k t).trans q⟩

#print axioms wideCalibrate
end RegisterLimit.Readout
