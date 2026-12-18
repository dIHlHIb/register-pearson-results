import GroupSpace
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] small
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int} {J : Nat}
attribute [local instance] laneGroup dualGroup
variable {F A B : V (Dual J)}


/-- Each point in the support has its own pair of input witnesses. -/
def Reach {J : Nat} (s : List Row) (r : Int) (F A : V (Dual J)) :=
  ∀ z, A z=true → ∃ x y u v b c, Run s x u b ∧ Run s y v c ∧ r≤x-y ∧
    F (z+delta (entry J u b) (entry J v c))=true

theorem Reach.zero : Reach s r F nilV := fun _ e => by contradiction

theorem Reach.add (a : Reach s r F A) (b : Reach s r F B) :
    Reach s r F (plusV A B) := by
  intro z e
  by_cases h : A z=true
  · exact a z h
  exact b z (by simpa [plusV,Bool.eq_false_iff.mpr h] using e)

theorem Reach.down (a : Reach s r F A) (h : q≤r) : Reach s q F A := by
  intro z e
  obtain ⟨x,y,u,v,b,c,p,l,m,n⟩ := a z e
  exact ⟨x,y,u,v,b,c,p,l,by omega,n⟩

theorem Reach.push {a : Nat} (u : Reach s r B A)
    (v : Lives ((book J) f) 255 a F B) (e : q≤r+a) : Reach (f::s) q F A := by
  intro z l
  obtain ⟨x,y,c,b,o,p,X,Y,h,t⟩ := u z l
  obtain ⟨m,n,H,J,K⟩ := v _ t
  refine ⟨_,_,_,_,_,_,.cons m H X,.cons n (by omega) Y,by omega,?_⟩
  rw [entryAdd,entryAdd,glue,←add_assoc]
  exact K

theorem Reach.join (u : Reach s r B A) (v : Reach t q F B) : Reach (s++t) (r+q) F A := by
  intro z l
  obtain ⟨x,y,c,b,o,p,X,Y,h,t'⟩ := u z l
  obtain ⟨m,n,a,k,g,f',U,V,j,l'⟩ := v _ t'
  refine ⟨_,_,_,_,_,_,Readout.join X U,Readout.join Y V,by omega,?_⟩
  rw [entryAdd,entryAdd,glue,add_comm (delta (entry J a g) _),←add_assoc]
  exact l'

/-- Approximate a block at a prescribed filtration depth. Splitting the first
    row by successive differences keeps all products with total index ≤ j. -/
theorem blockApprox {C P : Nat}
    (price : ∀ i, C ≤ gapAt 255 w i + P*i)
    (p : Paid (main J) (side J) w L d F) (s : List Row) (j : Nat) :
    ∃ A, Reach s ((C:Int)*s.length-P*(j:Int)) F A ∧
      Paid (main J) (side J) w L (d+(j+1)) (plusV F A) := by
  induction s generalizing F d j with
  | nil =>
    refine ⟨F,?_,by rw [cancelV];exact Paid.zero⟩
    intro z e
    refine ⟨_,_,_,_,_,_,.nil,.nil,?_,?_⟩
    · simp;rw [←Int.natCast_mul];omega
    rwa [delta,opposite,rightZero]
  | cons f s ih =>
    let goal : Int := C*((f::s).length:Int)-P*(j:Int)
    have stage (n : Nat) (hn : n≤j+1) :
        ∃ A B, Reach (f::s) goal F A ∧ Lives ((book J) f) 255 (gapAt 255 w (n-1)) F B ∧
          Paid (main J) (side J) w L (d+n) (plusV F B) ∧
          Paid (main J) (side J) w L (d+(j+1)) (plusV B A) := by
      induction n with
      | zero =>
        refine ⟨nilV,nilV,Reach.zero,fun _ e => by contradiction,by simpa using p,?_⟩
        rw [cancelV];exact Paid.zero
      | succ n prev =>
        obtain ⟨A,B,u,v,h,k⟩ := prev (by omega)
        obtain ⟨Z,z,y⟩ := approximate (j:=n+1) (axesWide J) (sideTwice J) p ((book J) f)
          (N:=255) (r:=gapAt 255 w n) (by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _)
        have paid := h.plus (y.weaken (show d+n≤d+(n+1) by omega))
        rw [vshuffle,cancelV,nv] at paid
        have le : gapAt 255 w n≤gapAt 255 w (n-1) := by
          cases n with
          | zero => exact Nat.le_refl _
          | succ t => exact smallerGap _ _ _
        obtain ⟨U,t,l⟩ := ih paid (j-n)
        have live := t.push ((v.weaken le).plus z) (q:=goal) (by
          unfold goal
          rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
              show ((j-n:Nat):Int)=(j:Int)-n by omega,Int.mul_sub]
          have e := price n
          have h' : (C:Int)≤(gapAt 255 w n:Int)+P*(n:Int) := by
            rw [←Int.natCast_mul,←Int.natCast_add];omega
          omega)
        rw [show d+n+(j-n+1)=d+(j+1) by omega] at l
        refine ⟨plusV A U,Z,u.add live,z,y,?_⟩
        have a := k.plus l
        rw [vshuffle,←vassoc B B,cancelV,nv] at a
        exact a
    obtain ⟨A,B,u,_,h,k⟩ := stage (j+1) (Nat.le_refl _)
    have a := h.plus k
    rw [←vassoc,ladder] at a
    exact ⟨A,u,a⟩

#print axioms blockApprox
end RegisterLimit.Weighted
