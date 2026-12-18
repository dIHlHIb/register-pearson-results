import LiftCount
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

theorem shortArc (big : 128≤Q) (e : ¬Exceptional Q f) {i j : Nat} (u : i≤255) (v : j≤255) :
    ∃ z : Int, (f.m i-f.m j)%(2*(Q:Int))=z%(2*(Q:Int)) ∧ -4≤z ∧ z≤4 := by
  have cut {d z : Int} {b : Bool} (p : Offset [f] d b) (l : z≤d%(2*(Q:Int))) (k : d%(2*(Q:Int))≤Q) :
      z≤4 := by
    apply Int.le_of_not_gt;intro a
    exact e ⟨b,(d%8).toNat,by omega,d,p,by omega,by omega,k⟩
  let a := f.m i-f.m j
  have hit := Offset.single f u v
  by_cases w : a%(2*(Q:Int))≤Q
  · exact ⟨a%(2*(Q:Int)),(Int.emod_emod ..).symm,
      by have := Int.emod_nonneg a (show 2*(Q:Int)≠0 by omega);omega,
      cut hit (Int.le_refl _) w⟩
  let z := a%(2*(Q:Int))-2*Q
  have lo := Int.emod_lt_of_pos a (show 0<2*(Q:Int) by omega)
  have r : a%(2*(Q:Int))=z%(2*(Q:Int)) := by
    unfold z;rw [Int.sub_emod (a%_) (2*(Q:Int)),Int.emod_emod,Int.emod_self,Int.sub_zero,Int.emod_emod]
  have m := congrMinus r
  rw [Int.emod_eq_of_lt (a:=-z) (by unfold z;omega) (by unfold z;omega)] at m
  have := cut (z:=-z) hit.rev (by rw [m];omega) (by rw [m];unfold z;omega)
  exact ⟨z,r,by omega,by unfold z;omega⟩

theorem sixSpaced (p : Nat → Int) : ∃ i j : Nat, j+51≤i ∧ i≤255 ∧ p i%5=p j%5 := by
  letI := RegisterBridge.cyclicGroup 5
  let c (i : Nat) : Fin 5 := ⟨(p (51*i)%5).toNat,by omega⟩
  apply Classical.byContradiction
  intro no
  have distinct (i j : Nat) (l : i<j) (r : j<6) : c i≠c j := by
    intro a
    have q := congrArg Fin.val a
    simp only [c] at q
    exact no ⟨51*j,51*i,by omega,by omega,by omega⟩
  have b := Nat.le_trans (Slope.imageLower c 6 distinct) (UniqueSum.bound _)
  exact (by decide : ¬6≤5) b

def Silent (Q : Nat) (f : Row) (b : Bool) :=
  ∃ i j : Nat, j+51≤i ∧ i≤255 ∧ (2*(Q:Int)) ∣ f.m i-f.m j ∧ xor (f.bit i) (f.bit j)=b

theorem silentGap (big : 128≤Q) (e : ¬Exceptional Q f) : ∃ b, Silent Q f b := by
  let p (i : Nat) := (f.m i-f.m 0+Q)%(2*(Q:Int))-Q
  have small (i : Nat) (u : i≤255) :
      (f.m i-f.m 0)%(2*(Q:Int))=p i%(2*(Q:Int)) ∧ -4≤p i ∧ p i≤4 := by
    obtain ⟨z,r,l,k⟩ := shortArc (j:=0) big e u (by decide)
    have w := congrPlus r (show (Q:Int)%(2*Q)=(Q:Int)%(2*Q) from rfl)
    rw [Int.emod_eq_of_lt (a:=z+Q) (by omega) (by omega)] at w
    unfold p;rw [w,Int.add_sub_cancel];exact ⟨r,l,k⟩
  obtain ⟨i,j,l,k,d⟩ := sixSpaced p
  obtain ⟨r,u,v⟩ := small i k
  obtain ⟨q,w,t⟩ := small j (by omega)
  obtain ⟨z,m,a,c⟩ := shortArc (j:=j) big e k (by omega)
  have y := congrPlus r (congrMinus q)
  rw [show f.m i-f.m 0+ -(f.m j-f.m 0)=f.m i-f.m j by omega,m] at y
  have := nearUnique y (by omega) (by omega)
  exact ⟨_,i,j,l,k,by rw [Int.dvd_iff_emod_eq_zero,m,show z=0 by omega,Int.zero_emod],rfl⟩

#print axioms silentGap
end RegisterLimit.Readout
