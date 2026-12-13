import GridGate
import DyadicBudget

/-! At a retained cell the path and terminal approximation budgets
    add, and centering uses the exact signal totals. -/
namespace DyadicTerminal
open MarginGap

def radius (err U h : Nat) := err + U*h*(h-1)*(h-2)
def centered (W : Nat) (dot sx sy : Int) := (W:Int)*dot-sx*sy
def estimate (W : Nat) (proxy sx sy : Int) := (W:Int)*proxy-6*sx*sy

theorem cap {W G err U h : Nat} (wp : 2≤W) (path : 32*G*err≤W^3)
    (leaf : 16*G*U*h*(h-1)*(h-2)≤6*W^3) :
    4*G*radius err U h<6*W^3 := by
  have pos := Nat.pow_pos (n:=3) (show 0<W by omega)
  unfold radius
  rw [Nat.mul_add]
  rw [show 32*G*err=8*(4*G*err) by change (8*4)*G*err=_; ac_rfl] at path
  rw [show 16*G*U*h*(h-1)*(h-2)=4*(4*G*(U*h*(h-1)*(h-2))) by
    change (4*4)*G*U*h*(h-1)*(h-2)=_; ac_rfl] at leaf
  omega

theorem propagate {W E : Nat} {dot proxy : Int} (sx sy : Int)
    (error : (6*dot-proxy).natAbs≤E) :
    (6*centered W dot sx sy-estimate W proxy sx sy).natAbs≤W*E := by
  have eq : 6*centered W dot sx sy-estimate W proxy sx sy=(W:Int)*(6*dot-proxy) := by
    unfold centered estimate
    rw [Int.mul_sub,Int.mul_sub,Int.mul_left_comm 6 (W:Int),Int.mul_assoc 6 sx sy]
    omega
  rw [eq,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ error

theorem sandwich {W E : Nat} {x y p q dot proxy : Int} (sx sy : Int)
    (error : (6*dot-proxy).natAbs≤E) :
    let c := centered W dot sx sy
    let z := estimate W proxy sx sy
    (test (6*p) q (x*y) (6*(z-((W*E:Nat):Int)))=true → test p q (x*y) (6*c)=true) ∧
    (test p q (x*y) (6*c)=true → test (6*p) q (x*y) (6*(z+((W*E:Nat):Int)))=true) := by
  exact GridGate.sandwich (S:=6) (by decide) (propagate (W:=W) sx sy error)

theorem both {W G err U h : Nat} {x y p q dot proxy sx sy : Int}
    (wp : 2≤W) (gp : 0<G)
    (hx : 9*((W:Int)*BlockError.weight W)≤12*x)
    (hy : 9*((W:Int)*BlockError.weight W)≤12*y)
    (pp : 0≤p) (qp : 0<q)
    (gap : Gap G p q (x*y) (6*centered W dot sx sy))
    (path : 32*G*err≤W^3) (leaf : 16*G*U*h*(h-1)*(h-2)≤6*W^3)
    (error : (6*dot-proxy).natAbs≤radius err U h) :
    let E := radius err U h
    let c := centered W dot sx sy
    let z := estimate W proxy sx sy
    test (6*p) q (x*y) (6*(z-((W*E:Nat):Int)))=test p q (x*y) (6*c) ∧
    test (6*p) q (x*y) (6*(z+((W*E:Nat):Int)))=test p q (x*y) (6*c) :=
  GridGate.both wp (by decide : 0<6) gp hx hy pp qp gap
    (propagate sx sy error) (cap wp path leaf)

/-- Path charges may differ on every level. The accumulated signed
    errors need only fit inside their aggregate absolute-value bound. -/
theorem along {W G n U h : Nat} {x y p q dot proxy sx sy : Int}
    (width D : Nat → Nat)
    (wp : 2≤W) (gp : 0<G)
    (hx : 9*((W:Int)*BlockError.weight W)≤12*x)
    (hy : 9*((W:Int)*BlockError.weight W)≤12*y)
    (pp : 0≤p) (qp : 0<q)
    (gap : Gap G p q (x*y) (6*centered W dot sx sy))
    (verified : ∀ j, j<n → 64*G*width j^3*D j*2^j≤W^3)
    (leaf : 16*G*U*h*(h-1)*(h-2)≤6*W^3)
    (error : (6*dot-proxy).natAbs≤
      radius (((List.range n).map (fun j => width j^3*D j)).sum) U h) :
    let E := radius (((List.range n).map (fun j => width j^3*D j)).sum) U h
    let c := centered W dot sx sy
    let z := estimate W proxy sx sy
    test (6*p) q (x*y) (6*(z-((W*E:Nat):Int)))=test p q (x*y) (6*c) ∧
    test (6*p) q (x*y) (6*(z+((W*E:Nat):Int)))=test p q (x*y) (6*c) :=
  both wp gp hx hy pp qp gap (DyadicBudget.path width D n verified) leaf error

#print axioms along
#print axioms cap
#print axioms propagate
#print axioms sandwich
#print axioms both
end DyadicTerminal
