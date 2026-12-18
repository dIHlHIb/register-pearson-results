import LookupSharp
import WeightBest
import WeightMixed
import LayerSplit
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Counting (count)
attribute [local instance] large small double
variable {D t N : Nat} {e : Code Pair10}

def asRow (e : Nat → Pair10) : Readout.Row :=
  ⟨fun i => (e i).1.val,fun i => decide ((e i).2=1)⟩

def asList (e : Code Pair10) : Nat → List Readout.Row
  | 0 => []
  | n+1 => asRow (e n)::asList e n

theorem asLen (e : Code Pair10) (n : Nat) : (asList e n).length=n := by
  induction n <;> simp_all [asList]

theorem restore (p : Pair10) : encode p.1.val (decide (p.2=1))=p := by
  rcases p with ⟨u,v⟩
  apply Prod.ext
  · apply Fin.ext
    change ((u.val:Int)%1024).toNat=u.val;omega
  change (if decide (v=1) then (1:Fin 2) else 0)=v
  have a : v=0 ∨ v=1 := by
    have h := v.isLt
    rcases show v.val=0 ∨ v.val=1 by omega with r|r
    · exact .inl (Fin.ext r)
    exact .inr (Fin.ext r)
  rcases a with rfl|rfl <;> rfl

theorem realize {x z : Int} {b : Bool} (p : Readout.Run (asList e t) x z b) :
    ∃ v, RegisterLower.Fits t 255 v ∧ x=count t v ∧ msg t e v=encode z b := by
  induction t generalizing x z b with
  | zero =>
    rw [asList] at p;cases p
    exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,rfl,rfl⟩
  | succ t ih =>
    rw [asList] at p
    cases p with
    | cons i h u =>
      obtain ⟨v,l,a,q⟩ := ih u
      refine ⟨_,extendFits l h,?_,?_⟩
      · rw [extendCount];omega
      rw [RegisterLower.extend_msg,q,encodeAdd]
      exact congrArg (fun x => x+_) (restore (e t i)).symm

/-- A collision as two actual vectors of 256 bytes. -/
theorem pairCollision (e : Code Pair10) :
    ∃ x y, RegisterLower.Fits 256 255 x ∧ RegisterLower.Fits 256 255 y ∧
      msg 256 e x=msg 256 e y ∧ count 256 y+13054≤count 256 x := by
  obtain ⟨_,_,z,w,b,h,l,v,m⟩ := Readout.lookupCollision (asLen e 256)
  obtain ⟨x,X,p,q⟩ := realize h
  obtain ⟨y,Y,r,s⟩ := realize l
  exact ⟨_,_,X,Y,by rw [q,s];apply Prod.ext;exact Fin.ext (congrArg Int.toNat v);rfl,by omega⟩

theorem pairExact : Achieves Pair10 256 255 D ↔ 6527≤D := by
  constructor
  · rintro ⟨x,d,p⟩
    obtain ⟨u,v,a,b,c,w⟩ := pairCollision x
    have q := p _ a;have := p _ b
    rw [c] at q;omega
  intro p
  obtain ⟨s,d,n,q⟩ := (Readout.lookupExact D).mpr p
  rw [←n]
  exact ⟨_,_,compile q⟩

theorem eraseUnit :
    @Into (layout [10,1]).carrier Pair10 (layout [10,1]).group double := by
  letI := (layout [10,1]).group
  let f : (layout [10,1]).carrier → Pair10 := fun x => (x.1,x.2.1)
  let d : Pair10 → (layout [10,1]).carrier := fun x => (x.1,x.2,(0:Fin 1))
  refine ⟨f,d,rfl,fun _ _ => rfl,?_⟩
  rintro ⟨u,v,⟨x,l⟩⟩
  change x<1 at l
  have : x=0 := by omega
  subst x;rfl

theorem tenOneExact (D : Nat) : LaneWorks [10,1] 256 255 D ↔ 6527≤D := by
  constructor
  · intro h
    letI := (layout [10,1]).group
    exact pairExact.mp (transport eraseUnit h)
  intro h
  obtain ⟨e,d,p⟩ := betterTenOne
  refine ⟨e,d,?_⟩
  intro x v
  have := p x v;omega

theorem bestSplitSharp {b : Nat} {L : List Nat} (total : b+L.sum=11)
    (pos : ∀ a∈L,0<a) (maximal : ∀ a∈L,a≤b) (split : b≤10)
    (ok : LaneWorks (b::L) 256 255 D) :
    (b=10 ∧ L=[1] ∧ 6527≤D) ∨ 10792≤D := by
  rcases bestSplit total pos maximal split ok with ⟨rfl,rfl,_⟩|p
  · exact .inl ⟨rfl,rfl,(tenOneExact D).mp ok⟩
  exact .inr p

#print axioms pairCollision
#print axioms pairExact
#print axioms tenOneExact
#print axioms bestSplitSharp
end RegisterLimit.Weighted
