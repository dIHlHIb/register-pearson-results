import CarrierLayout
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}


structure Data where
  phases : Nat
  period : Nat
  width : Nat
  carrier : Nat
  rounds : Nat
  padding : Nat
  spike : Int
  height : Seq
  base : Seq
  ripple : Seq
  template : Seq

namespace Data
variable (d : Data)

def span := d.rounds + d.carrier
def text := gapText (d.rounds*d.period) d.padding (series d.phases d.period d.spike d.height)

structure Fits : Prop where
  even : d.phases%2=0
  some : 0<d.phases
  large : 2*d.phases≤d.period
  layout : d.width=d.span*d.period+d.padding
  pattern : Pattern d.phases d.period d.carrier (d.rounds*d.period) d.padding d.base d.ripple d.template
  centered : total d.width d.template=0
  positive : 0<cov d.width d.template d.template

def recent (j : Nat) : Seq := fun l => d.height (d.span+j-l)
def earlier (j : Nat) : Seq := fun l => d.height (d.span+j-l-1)
def peak (j : Nat) : Seq := fun l => d.spike*d.recent j l

def mass0 (j : Nat) (f : Int → Int) := total d.span (fun l =>
  f (d.peak j l)+((d.period-d.phases:Nat):Int)*f (d.earlier j l))

def jump (j : Nat) (f : Int → Int) :=
  total d.span (fun l => f (d.recent j l)-f (d.earlier j l))

def steps (t : Nat) : Int := ((t+1-d.phases:Nat):Int)

def base0 (j : Nat) := total d.carrier (fun l =>
  (d.peak j l+((d.period-d.phases:Nat):Int)*d.earlier j l)*d.base l)
def gain (j : Nat) := total d.carrier (fun l => (d.recent j l-d.earlier j l)*d.base l)
def extra (j t : Nat) := total d.carrier (fun l =>
  spin d.phases t (d.peak j l) (d.earlier j l) (d.recent j l)*d.ripple l)

theorem start (h : d.Fits) (hj : j<d.rounds) (ht : t<d.period) :
    j*d.period+t≤d.rounds*d.period ∧ d.rounds*d.period≤d.span*d.period := by
  have := Nat.mul_le_mul_right d.period (show j+1≤d.rounds by omega)
  rw [Nat.succ_mul] at this
  have := h.large
  exact ⟨by omega,Nat.mul_le_mul_right _ (by unfold span; omega)⟩

theorem raw (h : d.Fits) (hj : j<d.rounds) (ht : t<d.period)
    (f : Int → Int) (z : f 0=0) (kind : f=id ∨ f=fun x => x*x) :
    total d.width (fun k => f (shift d.text (j*d.period+t) k))=
      d.mass0 j f+d.steps t*d.jump j f := by
  have room : d.phases≤d.period := by have := h.large; omega
  have s := d.start h hj ht
  unfold shift text
  rw [h.layout,moments h.some room ht s.1 s.2 _ _ _ f z,mass0,jump,Int.mul_comm (d.steps t),
    ←factor,←add]
  apply congrSum
  intro l _
  unfold packet
  rcases kind with rfl|rfl
  · simp only [id]
    rw [mass h.some room ht]
    unfold amount steps peak recent earlier
    rw [Int.mul_comm _ ((t+1-d.phases:Nat):Int)]
  rw [squared h.some room ht]
  unfold amount steps peak recent earlier
  rw [Int.mul_comm _ ((t+1-d.phases:Nat):Int)]

theorem joint (h : d.Fits) (hj : j<d.rounds) (ht : t<d.period) :
    cov d.width (shift d.text (j*d.period+t)) d.template=
      (d.width:Int)*(d.base0 j+d.steps t*d.gain j+d.extra j t) := by
  have s := d.start h hj ht
  rw [cov,h.centered,Int.mul_zero,Int.sub_zero]
  congr 1
  have len : d.width=d.rounds*d.period+d.padding+d.carrier*d.period := by
    rw [h.layout,span,Nat.add_mul]; omega
  unfold shift text
  rw [len,dot h.some (by have := h.large; omega) ht s.1 rfl _ _ h.pattern,base0,gain,extra,
    Int.mul_comm (d.steps t),←factor,←add,←add]
  apply congrSum
  intro l _
  unfold packet
  rw [product h.some h.even h.large ht]
  unfold amount steps peak recent earlier span
  rw [Int.add_mul _ (_ * _),Int.mul_comm ((t+1-d.phases:Nat):Int),Int.mul_right_comm _ _ (d.base l)]

def square (x : Int) := x*x
def offset (j : Nat) : Int := d.mass0 j id
def delta (j : Nat) : Int := d.jump j id
def level (j : Nat) := (d.width:Int)*d.mass0 j square-d.offset j*d.offset j
def slope (j : Nat) := (d.width:Int)*d.jump j square-2*(d.offset j*d.delta j)

theorem expand (u v i x y w : Int) :
    w*(x+i*y)-(u+i*v)*(u+i*v) = w*x-u*u+i*(w*y-2*(u*v))-(i*v)*(i*v) := by
  rw [Int.mul_add,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_sub,
    show u*(i*v)=i*(u*v) by ac_rfl,show i*v*u=i*(u*v) by ac_rfl,
    show w*(i*y)=i*(w*y) by ac_rfl,show i*(2*(u*v))=2*(i*(u*v)) by ac_rfl]
  omega

theorem spread (h : d.Fits) (hj : j<d.rounds) (ht : t<d.period) :
    cov d.width (shift d.text (j*d.period+t)) (shift d.text (j*d.period+t))=
      d.level j+d.steps t*d.slope j-(d.steps t*d.delta j)*(d.steps t*d.delta j) := by
  have m := d.raw h hj ht id rfl (.inl rfl)
  have e := d.raw h hj ht square rfl (.inr rfl)
  rw [cov]
  change (d.width:Int)*total d.width (fun k => square (shift d.text (j*d.period+t) k)) -
    total d.width (shift d.text (j*d.period+t))*total d.width (shift d.text (j*d.period+t))=_
  simp only [id] at m
  rw [e,m]
  exact expand _ _ _ _ _ _

#print axioms joint
#print axioms spread
end Data
end Carrier
