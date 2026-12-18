import StableOrigin
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

theorem twotorsion {M : Int} (z : M ∣ w+w) (d : Int) (b : Bool) :
    (if wire b d then w else 0)%M=(d*(if b then w else 0))%M := by
  have zero : M ∣ d/2*(w+w) := by
    obtain ⟨r,e⟩ := z
    exact ⟨d/2*r,by rw [e,Int.mul_left_comm]⟩
  rw [show w+w=2*w by omega,Int.mul_left_comm] at zero
  cases b
  · simp [wire]
  unfold wire
  by_cases p : d%2=1
  · simp only [p,if_true]
    rw [show d*w=2*(d/2*w)+w by rw [←Int.mul_assoc,show 2*(d/2)*w+w=(2*(d/2)+1)*w by rw [Int.add_mul,Int.one_mul],show 2*(d/2)+1=d by omega]]
    rw [Int.add_emod,Int.dvd_iff_emod_eq_zero.mp zero,Int.zero_add,Int.emod_emod]
  simp only [p,if_false,if_true]
  rw [show d*w=2*(d/2*w) by rw [←Int.mul_assoc,show 2*(d/2)=d by omega]]
  simp [Int.dvd_iff_emod_eq_zero.mp zero]

theorem toggled {M : Int} (z : M ∣ w+w) (b c : Bool) :
    (if xor b c then w else 0)%M=((if b then w else 0)+(if c then w else 0))%M := by
  cases b <;> cases c <;> simp [Int.dvd_iff_emod_eq_zero.mp z]

theorem OnAxis.expand (h : OnAxis Q a b w f) (z : 16*(Q:Int) ∣ w+w) (l : i≤255) :
    (f.m i-f.m 0)%(16*(Q:Int)) =
    (grade Q f i*(a+(if b then w else 0))+(if xor (f.bit i) (f.bit 0) then w else 0))%(16*(Q:Int)) := by
  have p := congrDiff.mpr (h i l)
  unfold offBy markBit at p
  rw [toggled z] at p
  have E := congrPlus (show (if xor (f.bit i) (f.bit 0) then w else 0)%(16*(Q:Int))=_
    from rfl) (twotorsion z (grade Q f i) b)
  have L := congrDiff.mp (p.trans E)
  apply congrDiff.mpr
  rw [Int.mul_add]
  obtain ⟨t,r⟩ := L;exact ⟨t,by omega⟩

theorem Ruler.inverse (r : Ruler Q a b s) (z : 16*(Q:Int) ∣ w+w) :
    ∃ v : Int, ((a+if b then w else 0)*v)%(16*(Q:Int))=1 := by
  apply unitWide _ r.cal.toTightFit
  have n := Int.dvd_trans (show (2:Int) ∣ 8 from ⟨4,rfl⟩) (downEight r.cal)
  have u := Int.emod_emod_of_dvd a n
  rw [r.base] at u
  have e := Int.dvd_trans (show (4:Int) ∣ 16*(Q:Int) from ⟨4*Q,by omega⟩) z
  split <;> omega

#print axioms Ruler.inverse
end RegisterLimit.Readout
