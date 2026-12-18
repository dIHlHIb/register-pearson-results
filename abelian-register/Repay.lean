import Offsets
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

theorem selfUnit {M : Int} (o : x%2=1) (p : (x+x)%M=2%M) (l : 1<M) :
    (x*x)%M=1 := by
  have A := congrDiff.mp p
  have B : M ∣ (x*x-1) := by
    rw [show x*x-1=(x+x-2)*((x+1)/2) by
      rw [show x+x-2=(x-1)*2 by omega,Int.mul_assoc,
          show 2*((x+1)/2)=x+1 by omega,Int.sub_mul,Int.one_mul,Int.mul_add,Int.mul_one];omega]
    obtain ⟨t,e⟩ := A
    exact ⟨t*((x+1)/2),by rw [e,Int.mul_assoc]⟩
  exact (congrDiff.mpr B).trans (Int.emod_eq_of_lt (by decide) l)

theorem repay (big : 64≤Q) (k : Rated u C h w) (l : C≤2) (p : w=2*h) (h2 : h≤2)
    (o : x%2=1) (a : (x+x)%(16*(Q:Int))=2%(16*(Q:Int)))
    (r : Extras Q s) (m : Walk Q t x b 11) (len : u.length=h)
    (n : Offer v 0 false (51*(v.length:Int)))
    (z : Sharp (16*(Q:Int)) (u++((s++t)++v))) : False := by
  have tr : ∀ f, Traces f (project Q x 0 f) := by
    intro f i j _ _ q w
    simp [project,projected,q,w]
  obtain ⟨j,d,i,L,R,y,E,F,A,H⟩ := longOrShort big (k.trace tr) l p h2 (by rw [List.length_map,len]) b
  obtain ⟨c,B,g,D,G⟩ := bulkOffsets a r m i L R
  obtain ⟨w,W,N⟩ := n
  obtain ⟨u',U,Z⟩ := (projectGauge (Q:=Q) (w:=0) (r:=x) (by simp)).back (by simp) A
  simp only [ite_self,Int.add_zero] at Z
  have I := selfUnit o a (by omega)
  have J : (u'+c)%(16*(Q:Int))=0 := by
    have X := undoWide I u'
    rw [Int.mul_comm x u',← Z,E,Int.mul_emod,Int.emod_emod,←Int.mul_emod,
        Int.mul_neg] at X
    rw [Int.add_emod,← X,B,←Int.add_emod,show -(x*(8*j+d))+x*(8*j+d)=0 by omega,Int.zero_emod]
  have Y := U.add (D.add W)
  rw [Bool.xor_false,Bool.xor_self,Int.add_zero] at Y
  have := z Y (Int.dvd_iff_emod_eq_zero.mpr J)
  rw [List.length_map] at H
  simp only [List.length_append] at this G
  omega

#print axioms repay
end RegisterLimit.Readout.Cut
