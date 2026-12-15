import SharpSubsets
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

theorem assoc (A B C : G → Prop) : plus (plus A B) C=plus A (plus B C) := by
  funext x; apply propext
  constructor
  · rintro ⟨_,z,⟨x,y,a,b,rfl⟩,c,rfl⟩
    exact ⟨x,_,a,⟨y,z,b,c,rfl⟩,(add_assoc _ _ _).symm⟩
  rintro ⟨x,_,a,⟨y,z,b,c,rfl⟩,rfl⟩
  exact ⟨_,z,⟨x,y,a,b,rfl⟩,c,add_assoc _ _ _⟩

theorem groupSafe (az : A 0) (_bz : B 0) (cz : C 0) :
    apart (plus A B) C ∧ apart A B ↔ apart A (plus B C) ∧ apart B C := by
  constructor
  · rintro ⟨h,u⟩
    refine ⟨?_,h.symm.sub (subRight az B) |>.symm⟩
    rintro x _ a ⟨y,z,b,c,rfl⟩ e
    rw [←add_assoc] at e
    obtain ⟨t,rfl⟩ := h _ _ ⟨x,y,a,b,rfl⟩ c e
    obtain ⟨rfl,rfl⟩ := u _ _ a b t
    exact ⟨rfl,zero_add _⟩
  rintro ⟨h,u⟩
  refine ⟨?_,h.sub (subLeft B cz)⟩
  rintro _ z ⟨x,y,a,b,rfl⟩ c e
  rw [add_assoc] at e
  obtain ⟨rfl,t⟩ := h _ _ a ⟨y,z,b,c,rfl⟩ e
  obtain ⟨rfl,rfl⟩ := u _ _ b c t
  exact ⟨zero_add _,rfl⟩

def empty (x : G) := x=0

theorem nilLeft (A : G → Prop) : plus empty A=A := by
  funext x; apply propext
  refine ⟨?_,subRight (show empty (0:G) from rfl) _ _⟩
  rintro ⟨y,z,(rfl : y=0),hz,rfl⟩
  rwa [zero_add]

theorem nilApart (A : G → Prop) : apart empty A := by
  rintro x y (rfl : x=0) _ e
  exact ⟨rfl,by rwa [zero_add] at e⟩

def sums : List G → G → Prop
  | [] => empty
  | x::p => plus (ray x 1) (sums p)

def valid : List G → Prop
  | [] => True
  | x::p => Free x 1 ∧ valid p ∧ apart (ray x 1) (sums p)

inductive Weights (d : G) : List G → Nat → Prop where
  | nil : Weights d [] 0
  | cons {k n : Nat} {p : List G} {x : G} :
    0<k → x=mul d k → Weights d p n → Weights d (x::p) (k+n)

theorem Weights.size (h : Weights d p n) : p.length≤n := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => rw [List.length_cons]; omega

theorem Weights.perm (h : Weights d p n) (g : p.Perm q) : Weights d q n := by
  induction g generalizing n with
  | nil => exact h
  | cons a g ih => cases h with | cons w e t => exact .cons w e (ih t)
  | swap a b p =>
    cases h with
    | cons w e t =>
      cases t with
      | cons v f r => rw [Nat.add_left_comm]; exact .cons v f (.cons w e r)
  | trans _ _ ih ik => exact ik (ih h)

theorem bottom (p : List G) : sums p 0 := by
  induction p with
  | nil => rfl
  | cons x p ih => exact subLeft _ ih _ (origin _ _)

def trail : (p : List G) → valid p → Walk (sums p) p.length
  | [],_ => ⟨fun _ => 0,rfl,fun _ _ h g => by simp at g; omega⟩
  | x::p,h => by
    rw [List.length_cons,Nat.add_comm]
    exact Walk.join (path h.1) (trail p h.2.1) (origin _ _) (bottom _) h.2.2

theorem app (p q : List G) : sums (p++q)=plus (sums p) (sums q) := by
  induction p with
  | nil => exact (nilLeft _).symm
  | cons x p ih => rw [List.cons_append,sums,sums,ih,assoc]

theorem guardApp : valid (p++q) ↔ valid p ∧ valid q ∧ apart (sums p) (sums q) := by
  induction p with
  | nil => exact ⟨fun h => ⟨trivial,h,nilApart _⟩,fun h => h.2.1⟩
  | cons x p ih =>
    rw [List.cons_append,valid,valid,ih,app,sums]
    have := groupSafe (origin x 1) (bottom p) (bottom q)
    exact ⟨fun ⟨g,⟨v,w,e⟩,b⟩ => ⟨⟨g,v,(this.mpr ⟨b,e⟩).2⟩,w,(this.mpr ⟨b,e⟩).1⟩,
      fun ⟨⟨g,v,b⟩,w,e⟩ => ⟨g,⟨v,w,(this.mp ⟨e,b⟩).2⟩,(this.mp ⟨e,b⟩).1⟩⟩


def total : List G → G
  | [] => 0
  | x::p => x + total p

theorem permSums (g : p.Perm q) : sums p=sums q ∧ total p=total q ∧ (valid p ↔ valid q) := by
  induction g with
  | nil => exact ⟨rfl,rfl,Iff.rfl⟩
  | cons x _ ih => rw [sums,sums,total,total,valid,valid,ih.1,ih.2.1,ih.2.2]; simp
  | swap x y p =>
    rw [sums,sums,sums,sums,←assoc,←assoc,plusSwap (ray x 1),total,total,total,total,
      ←add_assoc,←add_assoc,add_comm x y]
    have f (x y : G) : valid (x::y::p) → valid (y::x::p) := by
      rintro ⟨g,⟨t,v,e⟩,a⟩
      obtain ⟨u,b⟩ := (groupSafe (origin x 1) (origin y 1) (bottom p)).mpr ⟨a,e⟩
      rw [plusSwap] at u
      obtain ⟨z,w⟩ := (groupSafe (origin y 1) (origin x 1) (bottom p)).mp ⟨u,b.symm⟩
      exact ⟨t,⟨g,v,w⟩,z⟩
    exact ⟨rfl,rfl,f _ _,f _ _⟩
  | trans _ _ u v => exact ⟨u.1.trans v.1,u.2.1.trans v.2.1,u.2.2.trans v.2.2⟩

theorem single (x : G) : ray x 1 x := ⟨1,by omega,(rightZero _).symm⟩

theorem takes (h : x∈p) : sums p x := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  rw [(permSums List.perm_middle).1,sums]
  exact subLeft _ (bottom _) _ (single _)

theorem complement (h : sums p x) : ∃ y, sums p y ∧ x+y=total p := by
  induction p generalizing x with
  | nil =>
    change x=0 at h
    exact ⟨0,bottom _,by rw [h,zero_add]; rfl⟩
  | cons z p ih =>
    obtain ⟨_,v,⟨i,hi,rfl⟩,hv,rfl⟩ := h
    obtain ⟨w,hw,e⟩ := ih hv
    rw [total,←e]
    rcases Nat.eq_zero_or_pos i with rfl|g
    · exact ⟨_,⟨z,w,single z,hw,rfl⟩,by
        rw [show mul z 0=0 from rfl,zero_add,←add_assoc,add_comm v z,add_assoc]⟩
    exact ⟨w,subRight (origin _ _) _ _ hw,by
      rw [show i=1 by omega,show mul z 1=z from rightZero _,add_assoc]⟩

theorem allTaken (p : List G) : sums p (total p) := by
  obtain ⟨x,hx,e⟩ := complement (bottom p)
  rwa [←e,zero_add]

theorem plusRay (d : G) (n m : Nat) : plus (ray d n) (ray d m)=ray d (n+m) := by
  funext x; apply propext; constructor
  · rintro ⟨_,_,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨_,Nat.add_le_add hi hj,(mul_add _ _ _).symm⟩
  rintro ⟨k,h,rfl⟩
  exact ⟨_,_,⟨min n k,by omega,rfl⟩,⟨k-min n k,by omega,rfl⟩,
    by rw [←mul_add,show min n k+(k-min n k)=k by omega]⟩

theorem copies (d : G) (n : Nat) : sums (List.replicate n d)=ray d n := by
  induction n with
  | zero =>
    funext x; apply propext
    refine ⟨fun h => ⟨0,by omega,h⟩,?_⟩
    rintro ⟨k,h,rfl⟩; rw [show k=0 by omega]; rfl
  | succ n ih => rw [List.replicate_succ,sums,ih,plusRay,Nat.add_comm]

end Mixed
end WordSum
