import MixedSaturation
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

def joint (p : List G) (l : List (Row G)) := plus (reach l) (sums p)

def Good (p : List G) (l : List (Row G)) := valid p ∧ safe l ∧ apart (reach l) (sums p)

def Lift (p : List G) (l : List (Row G)) :=
  ∃ d n m, Weights d p n ∧ Letters d l m ∧ Free d (m+n) ∧ joint p l=ray d (m+n)

def price (p : List G) (l : List (Row G)) := cost l+2*p.length

theorem first (p : List G) (l : List (Row G)) : joint p l 0 :=
  subLeft _ (bottom _) _ (member l)

theorem zeroRow (p : List G) : joint p []=sums p := nilLeft _

theorem cons (a : Row G) (p : List G) (l : List (Row G)) :
    joint p (a::l)=plus a.set (joint p l) := assoc _ _ _

theorem goodCons : Good p (a::l) ↔ Good p l ∧ apart a.set (joint p l) := by
  unfold Good joint
  rw [safe]
  have m := groupSafe (base a) (member l) (bottom p)
  exact ⟨fun ⟨v,⟨w,x⟩,y⟩ => ⟨⟨v,w,(m.mp ⟨y,x⟩).2⟩,(m.mp ⟨y,x⟩).1⟩,
    fun ⟨⟨v,w,x⟩,y⟩ => ⟨v,⟨w,(m.mpr ⟨y,x⟩).2⟩,(m.mpr ⟨y,x⟩).1⟩⟩

theorem Good.perm (g : Good p l) (h : l.Perm r) : Good p r :=
  ⟨g.1,safePerm h g.2.1,by rw [←reachPerm h]; exact g.2.2⟩

theorem jointPerm (p : List G) (h : l.Perm r) : joint p l=joint p r := by
  unfold joint; rw [reachPerm h]

theorem Lift.perm (g : Lift p l) (h : l.Perm r) : Lift p r := by
  obtain ⟨d,n,m,x,y,f,t⟩ := g
  exact ⟨d,n,m,x,lettersPerm h y,f,(jointPerm _ h).symm.trans t⟩

theorem pricePerm (p : List G) (h : l.Perm r) : price p l=price p r := by
  unfold price; rw [costPerm h]

@[simp] theorem priceCons (a : Row G) (p : List G) (l : List (Row G)) :
    price p (a::l)=a.n+2+price p l := by unfold price; rw [costCons,Nat.add_assoc]

theorem ceiling (p : List G) (l : List (Row G)) :
    price p l+l.length≤2*(mass l+p.length) := by
  unfold price cost
  have := massFloor l
  omega

def Good.walk (h : Good p l) : Walk (joint p l) (mass l+p.length) :=
  Walk.join (whole l h.2.1) (trail p h.1) (member _) (bottom _) h.2.2

theorem Good.floor (h : Good p l) : mass l+p.length+1≤card (joint p l) := by
  let w := h.walk
  apply Nat.le_trans (imageLower w.p (mass l+p.length+1) (fun i j t u => w.diff t (by omega)))
  apply mono
  rintro _ ⟨i,b,rfl⟩
  rcases Nat.eq_zero_or_pos i with rfl|q
  · rw [w.start]; exact first _ _
  exact (w.belongs q (by omega)).1

theorem freeLift (h : Ordered p) : Lift p [] := by
  obtain ⟨d,n,w,f,s⟩ := h
  exact ⟨d,n,0,w,.nil,by simpa,by rw [zeroRow,Nat.zero_add,s]⟩

theorem more (h : Good p (a::l)) (g : Lift p l) (bad : ¬Lift p (a::l)) :
    2*(mass l+p.length)+a.n+1≤card (joint p (a::l)) := by
  obtain ⟨d,n,m,w,t,f,e⟩ := g
  obtain ⟨u,v⟩ := goodCons.mp h
  have low := u.floor
  rw [e,raySize f] at low
  rw [e] at v
  rw [cons,plusSwap,e]
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨j,c,b,q⟩ := extension (a:=a) f v.symm (by omega)
  exact bad ⟨d,n,j+m,w,.cons c t,by rwa [Nat.add_comm j m,Nat.add_assoc, Nat.add_comm j n,
    ←Nat.add_assoc],by rw [cons,plusSwap,e,q,show j+m+n=m+n+j by omega]⟩

theorem spend (h : Good p (a::l)) :
    card a.set+card (joint p l)≤card (joint p (a::l))+1 := by
  rw [cons]; exact scherk _ _ (base _) (first _ _) (goodCons.mp h).2

theorem wind (h : Good p (a::l)) (t : Periodic (joint p l)) :
    card (joint p l)+2*a.n≤card (joint p (a::l)) := by
  rw [cons,plusSwap]
  exact periodicGrow (rowWalk _) (first _ _) (base _) (goodCons.mp h).2.symm t

#print axioms more

end Mixed
end WordSum
