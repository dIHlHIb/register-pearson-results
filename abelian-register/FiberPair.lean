import FiberModel
import LiftInduction
import LookupBridge
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Counting (count)
open Weighted
variable {G H : Type} [Group G] [Group H] {B N D t k J b : Nat} {L : List Nat}

attribute [local instance] small laneGroup dualGroup

def asRow (e : Nat → (Dual J)) : Readout.Row :=
  ⟨fun i => (e i).1.val,fun i => decide ((e i).2=1)⟩

def asList (e : Code (Dual J)) : Nat → List Readout.Row
  | 0 => []
  | n+1 => asRow (e n)::asList e n

theorem asLen (e : Code (Dual J)) (n : Nat) : (asList e n).length=n := by
  induction n <;> simp_all [asList]

theorem restore (p : (Dual J)) : entry J p.1.val (decide (p.2=1))=p := by
  rcases p with ⟨u,v⟩
  apply Prod.ext
  · apply Fin.ext
    rw [entryNat];simp [Fin.val_ofNat',Nat.mod_eq_of_lt u.isLt]
  change (if decide (v=1) then (1:Fin 2) else 0)=v
  have a : v=0 ∨ v=1 := by
    have h := v.isLt
    rcases show v.val=0 ∨ v.val=1 by omega with r|r
    · exact .inl (Fin.ext r)
    exact .inr (Fin.ext r)
  rcases a with rfl|rfl <;> rfl

theorem realize {x z : Int} {b : Bool} (p : Readout.Run (asList e t) x z b) :
    ∃ v, RegisterLower.Fits t 255 v ∧ x=count t v ∧ msg t e v=entry J z b := by
  induction t generalizing x z b with
  | zero =>
    rw [asList] at p;cases p
    exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,rfl,(entryZero J).symm⟩
  | succ t ih =>
    rw [asList] at p
    cases p with
    | cons i h u =>
      obtain ⟨v,l,a,q⟩ := ih u
      refine ⟨_,extendFits l h,?_,?_⟩
      · rw [extendCount];omega
      rw [RegisterLower.extend_msg,q,entryAdd]
      exact congrArg (fun x => x+_) (restore (e t i)).symm

theorem dualCollision (big : 8≤k) (e : Code (Dual (k+2))) :
    ∃ x y, RegisterLower.Fits (2^k) 255 x ∧ RegisterLower.Fits (2^k) 255 y ∧
      msg (2^k) e x=msg (2^k) e y ∧ count (2^k) y+51*2^k≤count (2^k) x+2 := by
  obtain ⟨d,⟨_,_,z,w,b,h,l,rfl,m⟩,v⟩ := Readout.dyadicForced k big _ (asLen e (2^k))
  obtain ⟨x,X,p,q⟩ := realize h
  obtain ⟨y,Y,r,s⟩ := realize l
  have d : 2^(k+2)=4*2^k := Readout.widePower rfl 2
  refine ⟨_,_,X,Y,?_,by omega⟩
  rw [q,s]
  apply Prod.ext
  · apply Fin.ext
    simp only [entry,d,Int.natCast_mul]
    exact congrArg Int.toNat (Readout.congrDiff.mpr v)
  rfl

theorem eraseUnit :
    @Into (layout [J,1]).carrier (Dual J) (layout [J,1]).group (dualGroup J) := by
  letI := (layout [J,1]).group
  let f : (layout [J,1]).carrier → (Dual J) := fun x => (x.1,x.2.1)
  let d : (Dual J) → (layout [J,1]).carrier := fun x => (x.1,x.2,(0:Fin 1))
  refine ⟨f,d,rfl,fun _ _ => rfl,?_⟩
  rintro ⟨u,v,⟨x,l⟩⟩
  change x<1 at l
  have : x=0 := by omega
  subst x;rfl

theorem pairDiameter (big : 8≤k)
    (p : @FiberBound (layout [k+2,1]).carrier (layout [k+2,1]).group (2^k) 255 B) :
    51*2^k≤B+2 := by
  letI := (layout [k+2,1]).group
  obtain ⟨e,w⟩ := p.move eraseUnit
  obtain ⟨x,y,l,r,u,v⟩ := dualCollision big e
  have := w x y l r u
  omega

#print axioms pairDiameter
end RegisterLimit.Binary
