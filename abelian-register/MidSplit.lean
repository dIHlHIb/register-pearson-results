import MidFree
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open WordSum (Free ray)
open WordSum.Mixed (total sums valid bottom)
variable {p a : List G} {t M : Nat}

def halves (N : Nat) : List (Nat → G) → List G
  | [] => []
  | f::l => value f (N/2)::delta (value f N) (value f (N/2))::halves N l

def slack (N : Nat) := (N+1)/2

theorem localSplit (h : a.Sublist (value f (N/2)::delta (value f N) (value f (N/2))::p)) :
    ∃ b i j g, b.Sublist p ∧ i≤N ∧ j≤N ∧ total a=g+total b ∧
      value f N+value f j=g+value f i ∧
      N+j+slack N*b.length≤i+slack N*a.length := by
  have x := delta_spec (value f N) (value f (N/2))
  cases h with
  | cons _ h =>
    cases h with
    | cons _ h =>
      exact ⟨_,N,0,0,h,by omega,by omega,(zero_add _).symm,
        by rw [baseValue,rightZero,zero_add],by omega⟩
    | cons₂ _ h =>
      refine ⟨_,N/2,0,_,h,by omega,by omega,rfl,by rw [baseValue,rightZero];exact x.symm,?_⟩
      rw [List.length_cons,Nat.mul_succ];unfold slack;omega
  | cons₂ _ h =>
    cases h with
    | cons _ h =>
      refine ⟨_,N,N/2,_,h,by omega,by omega,rfl,add_comm _ _,?_⟩
      rw [List.length_cons,Nat.mul_succ];unfold slack;omega
    | cons₂ _ h =>
      refine ⟨_,0,0,value f N,h,by omega,by omega,?_,rfl,?_⟩
      · rw [total,total,←add_assoc,add_comm (value f (N/2)),x]
      rw [List.length_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ];unfold slack;omega


theorem halfTotal (N : Nat) (f : Nat → G) (l : List (Nat → G)) :
    total (halves N (f::l))=value f N+total (halves N l) := by
  rw [halves,total,total,←add_assoc,add_comm (value f (N/2)),delta_spec]

theorem splitPath (h : a.Sublist (halves N l)) :
    ∃ x y i j, Send N l x i ∧ Send N l y j ∧
      total (halves N l)+y=total a+x ∧ N*l.length+j≤i+slack N*a.length := by
  induction l generalizing a with
  | nil =>
    rw [halves] at h
    cases h
    exact ⟨0,0,0,0,.nil,.nil,rfl,by simp⟩
  | cons f l ih =>
    obtain ⟨b,i,j,g,sub,hi,hj,eq,d,u⟩ := localSplit (f:=f) (N:=N) (p:=halves N l) h
    obtain ⟨x,y,s,t,c,e,m,z⟩ := ih sub
    refine ⟨_,_,_,_,.cons hi c,.cons hj e,?_,?_⟩
    · rw [halfTotal,shuffle,d,m,eq,shuffle g (total b)]
    rw [List.length_cons,Nat.mul_succ];omega

/-- Each row contributes two freely selectable steps at the midpoint. -/
theorem davenportBound (d : DavenportLE G M) (o : Achieves G t N D) :
    N*t≤2*D+slack N*(M-1) := by
  obtain ⟨e,dec,c⟩ := o
  obtain ⟨a,sub,te,f⟩ := trimFree (halves N (tables e t))
  obtain ⟨x,y,i,j,p,q,m,z⟩ := splitPath sub
  rw [te] at m
  have eq := cancel _ _ _ m
  rw [eq] at q
  have := collisionCost c (.refl _) p q
  have g := d a f
  have := Nat.mul_le_mul_left (slack N) (show a.length≤M-1 by omega)
  rw [tableCount] at z
  omega
#print axioms davenportBound

end RegisterLimit
