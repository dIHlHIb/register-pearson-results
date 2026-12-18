import StableTrade
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

def Popular (Q : Nat) (s : List Row) (p : Nat) :=
  ∃ i : Nat, 0<i ∧ i≤4 ∧ Large s 11 (Demand Q i (612+(p:Int)*i))

theorem popularFloor (h : Calibrated Q s) : Popular Q s 612 := by
  refine ⟨4,by decide,by decide,(forwardRows h).reduce (by have := h.big;omega) ?_⟩
  intro f m
  have z : grade Q f 0=0 := by
    have := h.big
    unfold grade
    rw [Int.sub_self,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega),Int.sub_self]
  exact ⟨m,_,255,0,by decide,by decide,by rw [z,m.2];rfl,by decide,rfl⟩

theorem popularCap {p : Nat} (q : Popular Q s p) : p≤2448 := by
  obtain ⟨i,l,u,t,_,len,a⟩ := q
  cases t with
  | nil => contradiction
  | cons f t =>
    obtain ⟨_,_,_,_,r,_,_,v,_⟩ := a f (by simp)
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤i by omega) (show (0:Int)≤p by omega)
    rw [Int.mul_one] at this;omega

theorem maxPrice (h : Calibrated Q s) :
    ∃ p, 612≤p ∧ Popular Q s p ∧ ¬ Popular Q s (p+1) := by
  obtain ⟨i,⟨p,l,v⟩,u⟩ := RegisterLower.least
    (fun i => ∃ p : Nat, i+p=2448 ∧ Popular Q s p) 1836 ⟨612,rfl,popularFloor h⟩
  have := u 1836 ⟨612,rfl,popularFloor h⟩
  refine ⟨p,by omega,v,?_⟩
  intro e
  have := popularCap e
  have := u (i-1) ⟨p+1,by omega,e⟩
  omega

def UpperHit (Q : Nat) (p : Nat) (f : Row) :=
  ∃ i : Nat, 0<i ∧ i≤4 ∧ Demand Q i (612+((p:Int)+1)*i) f

def LowerHit (Q : Nat) (p : Nat) (f : Row) :=
  ∃ i : Nat, 0<i ∧ i≤4 ∧ Demand Q (-(i:Int)) (613-(p:Int)*i) f

theorem oneOfFour {P : Nat → Row → Prop}
    (e : Large s n (fun f => ∃ i : Nat, 0<i ∧ i≤4 ∧ P i f))
    (l : 4*(m-1)<n) : ∃ i, 0<i ∧ i≤4 ∧ Large s m (P i) := by
  have v : Large s n (fun f => ∃ i, i<4 ∧ P (i+1) f) := by
    refine e.reduce (Nat.le_refl _) ?_
    rintro f ⟨i,d,k,r⟩
    exact ⟨i-1,by omega,by rwa [Nat.sub_add_cancel d]⟩
  obtain ⟨i,r,a⟩ := chooseClass (A:=fun i => P (i+1)) v l
  exact ⟨i+1,by omega,by omega,a⟩

theorem prices (h : Calibrated Q s) (fit : ExactFit Q s) :
    ∃ p, 612≤p ∧ ¬Large s 41 (UpperHit Q p) ∧ ¬Large s 73 (LowerHit Q p) := by
  obtain ⟨p,l,⟨i,u,v,m⟩,n⟩ := maxPrice h
  refine ⟨p,l,?_,?_⟩
  · intro e
    obtain ⟨j,r,t,b⟩ := oneOfFour (P:=fun i => Demand Q i (612+((p:Int)+1)*i)) (m:=11) e (by decide)
    exact n ⟨j,r,t,b⟩
  intro e
  obtain ⟨j,_,t,b⟩ := oneOfFour (P:=fun i => Demand Q (-(i:Int)) (613-(p:Int)*i)) (m:=19) e (by decide)
  exact noTrade h fit v u t m b

#print axioms prices
end RegisterLimit.Readout
