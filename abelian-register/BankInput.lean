import BankReserve
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code Fits extend msg extend_msg)
open Counting (count)

variable {v t : Nat}

theorem Send.join (p : Send N l x n) (s : Send N r y v) :
    Send N (l++r) (x+y) (n+v) := by
  induction p with
  | nil => simpa only [List.nil_append,zero_add,Nat.zero_add]
  | cons h _ ih => rw [List.cons_append,add_assoc,Nat.add_assoc];exact .cons h ih

theorem Send.reorder (p : Send N l x n) (e : l.Perm r) : Send N r x n := by
  induction e generalizing x n with
  | nil => exact p
  | cons _ _ ih =>
    cases p with
    | cons h p => exact .cons h (ih p)
  | swap f g l =>
    cases p with
    | @cons _ _ x _ _ h p =>
      cases p with
      | @cons _ _ y _ _ j s =>
        rw [←add_assoc,add_comm (value g x),add_assoc,Nat.add_left_comm]
        exact .cons j (.cons h s)
  | trans _ _ ih jh => exact jh (ih p)

theorem Send.countBound (p : Send N l x n) : n≤N*l.length := by
  induction p with
  | nil => simp
  | cons h _ ih => rw [List.length_cons,Nat.mul_succ];omega

def tables (e : Code G) : Nat → List (Nat → G)
  | 0 => []
  | t+1 => e t :: tables e t

omit [Group G] in
theorem tableCount (e : Code G) (t : Nat) : (tables e t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [tables,ih]

theorem extendCount (t y : Nat) (a : Nat → Nat) :
    count (t+1) (extend t y a)=y+count t a := by
  have prefixEq (k : Nat) (bound : k≤t) : count k (extend t y a)=count k a := by
    induction k with
    | zero => rfl
    | succ i ih => simp [count,ih (by omega), extend,show i≠t by omega]
  rw [count,prefixEq _ (by omega)]
  simp [extend,Nat.add_comm]

theorem Send.realize {e : Code G} (p : Send N (tables e t) x n) :
    ∃ a, Fits t N a ∧ count t a=n ∧ msg t e a=x+msg t e (fun _ => 0) := by
  induction t generalizing x n with
  | zero =>
    cases p
    exact ⟨fun _ => 0,by intro i h;omega,rfl,(zero_add _).symm⟩
  | succ t ih =>
    rw [tables] at p
    cases p with
    | @cons _ _ y k g h q =>
      obtain ⟨a,f,j,u⟩ := ih q
      refine ⟨extend t y a,?_,by rw [extendCount,j],?_⟩
      · intro i hi
        by_cases s : i=t
        · simp [extend,s,h]
        simpa [extend,s] using f i (by omega)
      rw [extend_msg,u]
      change e t y+(g+_)=(value (e t) y+g)+(e t 0+_)
      rw [shuffle, value,delta_spec];rfl

theorem collisionCost {e : Code G} {dec : G → Nat} (ok : Register.Works t N D e dec)
    (perm : (tables e t).Perm l) (p : Send N l x n) (q : Send N l x v) : n≤v+2*D := by
  obtain ⟨a,ha,na,ma⟩ := (p.reorder perm.symm).realize
  obtain ⟨b,hb,nb,mb⟩ := (q.reorder perm.symm).realize
  rw [←na,←nb]
  exact Register.collision ok a b ha hb (ma.trans mb.symm)

#print axioms collisionCost
end RegisterLimit
