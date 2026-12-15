import AllLengths
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- The nonempty choices in a word of length one or two. -/
inductive Short (G : Type) where
  | one (x : G)
  | two (x y : G)

def text : Short G → List G
  | .one x => [x]
  | .two x y => [x,y]

def factor : Short G → G → Prop
  | .one x,z => z=x
  | .two x y,z => z=x ∨ z=y ∨ z=x+y

def option (a : Short G) (z : G) := z=0 ∨ factor a z

theorem chooseOne : sums (x::p) z ↔ sums p z ∨ ∃ v, sums p v ∧ x+v=z := by
  constructor
  · rintro ⟨_,v,⟨i,h,rfl⟩,g,rfl⟩
    cases i with
    | zero => exact .inl (by rwa [show mul x 0=0 from rfl,zero_add])
    | succ i =>
      rw [show i=0 by omega,show mul x 1=x from rightZero _]
      exact .inr ⟨_,g,rfl⟩
  rintro (b|⟨v,h,rfl⟩)
  · exact subRight (origin _ _) _ _ b
  exact ⟨_,_,single _,h,rfl⟩

theorem oneSum (x z : G) : sums [x] z ↔ z=0 ∨ z=x := by
  rw [chooseOne]
  change z=0 ∨ (∃ v, v=0 ∧ x+v=z) ↔ _
  simp [rightZero,eq_comm]

theorem options (s : Short G) : sums (text s)=option s := by
  funext z; apply propext
  cases s with
  | one x => exact oneSum _ _
  | two x y =>
    rw [text,chooseOne,oneSum]
    constructor
    · rintro ((a|b)|⟨v,h,rfl⟩)
      · exact .inl a
      · exact .inr (.inr (.inl b))
      rcases (oneSum y v).mp h with rfl|rfl
      · exact .inr (.inl (rightZero _))
      exact .inr (.inr (.inr rfl))
    rintro (h|h)
    · exact .inl (.inl h)
    change z=x ∨ z=y ∨ z=x+y at h
    rcases h with rfl|rfl|rfl
    · exact .inr ⟨0,bottom _,rightZero _⟩
    · exact .inl (.inr rfl)
    exact .inr ⟨y,(oneSum y y).mpr (.inr rfl),rfl⟩

theorem validOne (x : G) : valid [x] ↔ x≠0 := by
  constructor
  · exact fun h => unit h.1 (by omega)
  intro nz
  refine ⟨?_,trivial,(nilApart _).symm⟩
  intro i p q
  rw [show i=1 by omega,show mul x 1=x from rightZero _]; exact nz

theorem legal (s : Short G) : valid (text s) ↔ ¬factor s 0 := by
  cases s with
  | one x => rw [text,validOne,factor,ne_eq,eq_comm]
  | two x y =>
    rw [text,show [x,y]=[x]++[y] from rfl,guardApp,validOne,validOne,factor]
    constructor
    · rintro ⟨a,b,c⟩ (t|t|t)
      · exact a t.symm
      · exact b t.symm
      exact a (c x y ((oneSum _ _).mpr (.inr rfl)) ((oneSum _ _).mpr (.inr rfl)) t.symm).1
    intro h
    refine ⟨fun e => h (.inl e.symm),fun e => h (.inr (.inl e.symm)),?_⟩
    intro u v b c e
    rcases (oneSum x u).mp b with rfl|rfl <;> rcases (oneSum y v).mp c with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,by rwa [zero_add] at e⟩
    · exact ⟨by rwa [rightZero] at e,rfl⟩
    exact (h (.inr (.inr e.symm))).elim

def choices : List (Short G) → G → Prop
  | [] => empty
  | s::l => plus (option s) (choices l)

def admissible : List (Short G) → Prop
  | [] => True
  | s::l => ¬factor s 0 ∧ admissible l ∧ apart (option s) (choices l)

theorem splitShort (s : List (Short G)) :
    sums (s.flatMap text)=choices s ∧ (valid (s.flatMap text) ↔ admissible s) := by
  induction s with
  | nil => exact ⟨rfl,Iff.rfl⟩
  | cons a s ih =>
    rw [List.flatMap_cons,app,guardApp,choices,admissible,options,legal,ih.1,ih.2]
    exact ⟨rfl,Iff.rfl⟩

#print axioms splitShort

end Mixed
end WordSum
