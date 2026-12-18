import CutTotal
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {A : Int} {B : Bool}

theorem timesEight (h : Ruler Q A B s) (l : 8 ∣ d) :
    (d*A)%(16*(Q:Int))=d%(16*(Q:Int)) := by
  obtain ⟨m,r⟩ := congrDiff.mp (h.base.trans (Int.emod_eq_of_lt (by decide)
    (show (1:Int)<2*Q by have := h.cal.big;omega)).symm)
  obtain ⟨k,rfl⟩ := l
  apply congrDiff.mpr
  exact ⟨k*m,by
    rw [show 8*k*A-8*k=8*k*(A-1) by rw [Int.mul_sub,Int.mul_one],r,
      Int.mul_assoc 8,Int.mul_left_comm k,←Int.mul_assoc 8,show 8*(2*(Q:Int))=16*Q by omega]⟩

theorem shortPair (h : Ruler Q A B s) (p : Within t s) (l : t.length=2)
    (e : Offset t x false) (even : x%2=0) :
    ∃ z : Int, -51≤z ∧ z≤51 ∧ x%(16*(Q:Int))=(z*A)%(16*(Q:Int)) := by
  let n := (x%8).toNat
  have a : n≤7 ∧ (n:Int)=x%8 ∧ n%2=0 := by unfold n;omega
  obtain ⟨v,k⟩ := p
  obtain ⟨u,⟨w,m⟩,i,j⟩ := h.many.after (k:=n) k (by omega)
  obtain ⟨y,tg,r⟩ := anchorSteps i j
  rw [show wire B n=false by unfold wire;split <;> first | omega | rfl] at tg
  have D : Offset (t++u) (x-y) false := by simpa [Int.sub_eq_add_neg] using e.add tg.rev
  have L : Within (t++u) s := ⟨w,by rw [List.append_assoc];exact (m.append_left t).trans k⟩
  have Y := congrDown r (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
  rw [Int.mul_emod (n:Int) A,h.base,Int.mul_one,Int.emod_emod] at Y
  have := congrDown Y (downEight h.cal)
  obtain ⟨z,q,b,c⟩ := D.short h.cal L (by rw [List.length_append];omega) (by omega)
  rw [List.length_append,i,l] at b c
  have := congrDown q (show (8:Int) ∣ 16*(Q:Int) from ⟨2*Q,by omega⟩)
  have R := congrPlus (q.trans (timesEight h (d:=z) (by omega)).symm) r
  rw [Int.sub_add_cancel,←Int.add_mul] at R
  exact ⟨_,by omega,by omega,R⟩

theorem unscale (h : Ruler Q A B s) (e : x%(16*(Q:Int))=(z*A)%(16*(Q:Int))) :
    x%(2*(Q:Int))=z%(2*(Q:Int)) := by
  have y := congrDown e (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
  rwa [Int.mul_emod z A,h.base,Int.mul_one,Int.emod_emod] at y

def nearGrade (Q : Nat) (d : Int) := (d+Q)%(2*(Q:Int))-Q

theorem nearPair (h : Ruler Q A B s) (p : Within [f,g] s) (e : Offset [f] x b)
    (k : Offset [g] y b) (par : x%2=y%2) :
    ∃ z : Int, -51≤z ∧ z≤51 ∧ (x+y)%(16*(Q:Int))=(z*A)%(16*(Q:Int)) ∧
      nearGrade Q x+nearGrade Q y=z := by
  obtain ⟨z,l,u,r⟩ := shortPair h p rfl (x:=x+y) (by simpa using e.add k) (by omega)
  obtain ⟨v,L,U,R⟩ := shortPair h p rfl (x:=x+ -y) (by simpa using e.add k.rev) (by omega)
  have X (w a : Int) (l : -102≤a) (u : a≤102) (g : (2*w)%(16*(Q:Int))=(a*A)%(16*(Q:Int))) :
      2*nearGrade Q w=a := by
    have y := congrDown g (show (2:Int) ∣ 16*(Q:Int) from ⟨8*Q,by omega⟩)
    have t := Int.emod_emod_of_dvd A (show 2 ∣ 2*(Q:Int) from ⟨Q,rfl⟩)
    rw [h.base] at t
    rw [Int.mul_emod a A,←t] at y
    have P : a%2=0 := by omega
    rw [show a*A=2*(a/2*A) by rw [←Int.mul_assoc,show 2*(a/2)=a by omega],
        show 16*(Q:Int)=2*(8*Q) by omega] at g
    have H := congrDown (congrDiff.mpr (show 8*(Q:Int) ∣ w-a/2*A by
      obtain ⟨o,m⟩ := congrDiff.mp g
      exact ⟨o,by rw [Int.mul_assoc] at m;omega⟩))
      (show 2*(Q:Int) ∣ 8*(Q:Int) from ⟨4,by omega⟩)
    rw [Int.mul_emod (a/2) A,h.base,Int.mul_one,Int.emod_emod] at H
    have D := congrPlus H (show (Q:Int)%(2*Q)=Q%(2*(Q:Int)) from rfl)
    have := h.cal.big
    rw [Int.emod_eq_of_lt (a:=a/2+Q) (by omega) (by omega)] at D
    unfold nearGrade;omega
  have H := congrPlus r R
  rw [show x+y+(x+ -y)=2*x by omega,←Int.add_mul] at H
  have T := congrPlus r (congrMinus R)
  rw [show x+y+ -(x+ -y)=2*y by omega,←Int.neg_mul,←Int.add_mul] at T
  have := X _ _ (by omega) (by omega) H
  have := X _ _ (by omega) (by omega) T
  exact ⟨z,l,u,r,by omega⟩

#print axioms nearPair
end RegisterLimit.Readout.Cut
