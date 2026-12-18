import LiftLocal
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

/-- Each displacement records a main-lane difference and the flag change.
    The actual byte sums are immaterial here. -/
def Offset (s : List Row) (d : Int) (b : Bool) :=
  ∃ x y a z u v, Run s x a u ∧ Run s y z v ∧ a-z=d ∧ xor u v=b

theorem Offset.single {i j : Nat} (f : Row) (u : i≤255) (v : j≤255) :
    Offset [f] (f.m i-f.m j) (xor (f.bit i) (f.bit j)) :=
  ⟨_,_,_,_,_,_,.cons i u .nil,.cons j v .nil,by simp,by simp⟩

theorem Offset.rev (h : Offset s d b) : Offset s (-d) b := by
  obtain ⟨x,y,a,z,u,v,l,r,q,c⟩ := h
  exact ⟨_,_,_,_,_,_,r,l,by omega,by rw [Bool.xor_comm,c]⟩

theorem Offset.add (h : Offset s d b) (e : Offset t a c) : Offset (s++t) (d+a) (xor b c) := by
  obtain ⟨x,y,z,w,u,v,l,r,q,rfl⟩ := h
  obtain ⟨X,Y,Z,W,U,V,L,R,Q,rfl⟩ := e
  exact ⟨_,_,_,_,_,_,join l L,join r R,by omega,
    by cases u <;> cases v <;> cases U <;> cases V <;> rfl⟩

theorem Offset.short (e : Offset t d false) (h : Calibrated Q s) (p : Within t s)
    (l : t.length≤16) (v : 8 ∣ d) :
    ∃ z : Int, d%(16*(Q:Int))=z%(16*(Q:Int)) ∧
      -4*(t.length:Int)-13≤z ∧ z≤4*(t.length:Int)+13 := by
  obtain ⟨x,y,z,w,b,c,X,Y,rfl,r⟩ := e
  have eq : b=c := by revert r;cases b <;> cases c <;> decide
  subst c
  exact h.short p l X Y v

theorem nearUnique {R : Int} (e : x%R=y%R) (l : -R<x-y) (u : x-y<R) : x=y := by
  by_cases a : x≤y
  · have t := Int.dvd_iff_emod_eq_zero.mp (congrDiff.mp e.symm)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at t;omega
  have t := Int.dvd_iff_emod_eq_zero.mp (congrDiff.mp e)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at t;omega

theorem shrinkEight {R : Int} (e : (8*x)%(8*R)=(8*y)%(8*R)) : x%R=y%R := by
  obtain ⟨c,e⟩ := congrDiff.mp e
  rw [Int.mul_assoc] at e
  exact congrDiff.mpr ⟨c,by omega⟩

theorem downEight (h : Calibrated Q s) : 8 ∣ (2*(Q:Int)) := by
  obtain ⟨n,e⟩ := h.dim
  have u : 2≤n := by
    by_cases l : n≤1
    · have := Nat.pow_le_pow_right (by decide : 0<2) l;have := h.big;omega
    omega
  obtain ⟨a,r⟩ := Nat.pow_dvd_pow 2 u
  rw [e,r,Int.natCast_mul]
  exact ⟨a,by omega⟩

#print axioms Offset.short
end RegisterLimit.Readout
