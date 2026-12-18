import CutExceptions
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {A : Int} {B : Bool}

theorem nearMod (Q : Nat) (x : Int) : x%(2*(Q:Int))=nearGrade Q x%(2*(Q:Int)) := by
  unfold nearGrade
  rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod,Int.add_sub_cancel]

theorem Priced.diff (p : Priced Q f) (h : 128≤Q) (l : i≤255) (u : j≤255) :
    -5≤nearGrade Q (f.m i-f.m j) ∧ nearGrade Q (f.m i-f.m j)≤5 := by
  have a := p.2 i j l u
  have b := p.2 j i u l
  have e := congrPlus (nearMod Q (f.m i-f.m j)) (nearMod Q (f.m j-f.m i))
  rw [show f.m i-f.m j+(f.m j-f.m i)=0 by omega] at e
  have k (d : Int) : nearGrade Q d<Q := by
    unfold nearGrade
    have := Int.emod_lt_of_pos (d+Q) (show 0<2*(Q:Int) by omega)
    omega
  have := k (f.m i-f.m j)
  have := k (f.m j-f.m i)
  have := unique e (by omega) (by omega)
  omega

theorem Priced.full (p : Priced Q f) (h : Calibrated Q s) :
    Graded Q f ∧ Division52 (grade Q f) := by
  have b := h.big
  have v (i : Nat) (l : i≤255) : -5≤grade Q f i ∧ grade Q f i≤5 :=
    p.diff b l (by decide)
  have E (i j : Nat) (l : i≤255) (u : j≤255) :
      nearGrade Q (f.m i-f.m j)=grade Q f i-grade Q f j := by
    have k := congrPlus (nearMod Q (f.m i-f.m 0)) (congrMinus (nearMod Q (f.m j-f.m 0)))
    rw [show f.m i-f.m 0+ -(f.m j-f.m 0)=f.m i-f.m j by omega,←Int.sub_eq_add_neg] at k
    have := v i l;have := v j u;have := p.diff b l u
    exact unique ((nearMod _ _).symm.trans k) (by unfold grade at *;omega) (by unfold grade at *;omega)
  have Price (i j : Nat) (l : i≤255) (u : j≤255) :
      (i:Int)-j≤51+52*(grade Q f i-grade Q f j) := by
    rw [←E i j l u];exact p.2 _ _ l u
  have z : grade Q f 0=0 := by
    unfold grade;rw [Int.sub_self,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega),Int.sub_self]
  have endp : grade Q f 255=4 := by
    have w : (f.m 255-f.m 0)%8=grade Q f 255%8 := congrDown (nearMod Q _) (downEight h)
    have := p.1.tail (i:=255) (j:=0) (by decide) (by decide)
    have := Price 255 0 (by decide) (by decide)
    have := v 255 (by decide)
    omega
  have inc (i j : Nat) (l : i≤j) (u : j≤255) : grade Q f i≤grade Q f j := by
    have := Price j i u (by omega);omega
  have D := division (q:=grade Q f) ⟨z,endp,inc,fun i j l u => by have := Price i j l u;omega⟩
  refine ⟨⟨⟨p.1,?_⟩,endp⟩,D⟩
  rintro ⟨c,n,_,d,⟨_,_,_,_,_,_,x,y,rfl,_⟩,_,l,u⟩
  cases x with
  | cons i I X =>
    cases y with
    | cons j J Y =>
      cases X;cases Y
      simp only [Int.add_zero] at l u
      have U := congrDown (nearMod Q (f.m i-f.m j)) (downEight h)
      have W := nearMod Q (f.m i-f.m j)
      rw [E i j I J] at W
      have := inc 0 i (by omega) I
      have := inc i 255 I (by decide)
      have := inc 0 j (by omega) J
      have := inc j 255 J (by decide)
      have := unique ((Int.emod_emod _ _).trans W) (by omega) (by omega)
      omega

#print axioms Priced.full
end RegisterLimit.Readout.Cut
