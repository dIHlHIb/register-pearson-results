import CutGrade
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

open Slope.Grid

def Taps (f : Row) (l : Nat) :=
  ∀ j, l≤j → j<8 → ∃ i, edge i j ∧ (f.m i=f.m (i+2^j) → f.bit i=f.bit (i+2^j) → False)

theorem Taps.weaken (h : Taps f 1) : Taps f 2 :=
  fun j k l => h j (by omega) l

theorem Taps.back (p : Taps g n) (q : Traces f g) : Taps f n := by
  intro i l u
  obtain ⟨j,e,h⟩ := p i l u
  refine ⟨j,e,fun a b => ?_⟩
  obtain ⟨r,v⟩ := q _ _ (Nat.le_trans (Nat.le_add_right _ _) e.1) e.1 a b
  exact h r v

def specialEdge : Nat → Nat
  | 1 => 48
  | 2 => 48
  | 3 => 48
  | 4 => 34
  | 5 => 18
  | _ => 0

theorem specialTaps (h : Small f) (p : ¬Pay f false 50) : Taps f 1 := by
  intro j l u
  have test : ∀ j : Fin 8, 1≤j.val → edge (specialEdge j) j ∧ specialEdge j≤49 ∧
      50≤specialEdge j+2^j.val := by decide
  obtain ⟨e,k,v⟩ := test ⟨j,u⟩ l
  obtain ⟨a,b⟩ := sameHead h p (by decide) k
  refine ⟨_,e,?_⟩
  intro y z
  have := same p e.1 (by decide) (z.symm.trans a)
  change 50≤specialEdge j+2^j at v
  change f.m (specialEdge j)=f.m (specialEdge j+2^j) at y
  change f.m (specialEdge j)=f.m 0 at b
  dsimp at *
  unfold R at *;omega

def sample : Nat → List Nat
  | 0 => [48,48,36,20,0,0]
  | 1 => [48,48,35,19,0,0]
  | 2 => [48,48,34,18,0,0]
  | 3 => [48,48,33,17,0,0]
  | 4 => [96,96,32,16,0,0]
  | 5 => [43,39,32,15,0,0]
  | 6 => [42,38,32,14,0,0]
  | 7 => [41,37,32,13,0,0]
  | 8 => [40,36,32,12,0,0]
  | 9 => [40,35,32,11,0,0]
  | 10 => [40,34,32,10,0,0]
  | 11 => [40,33,32,9,0,0]
  | 12 => [88,32,32,8,0,0]
  | 13 => [35,32,32,7,0,0]
  | 14 => [34,32,32,6,0,0]
  | 15 => [33,32,32,5,0,0]
  | 16 => [32,32,32,4,0,0]
  | 17 => [32,32,32,3,0,0]
  | 18 => [32,32,32,2,0,0]
  | 19 => [32,32,32,1,0,0]
  | 20 => [80,80,68,0,0,0]
  | 21 => [27,23,15,0,0,0]
  | 22 => [26,22,14,0,0,0]
  | 23 => [25,21,13,0,0,0]
  | 24 => [24,20,12,0,0,0]
  | 25 => [24,19,11,0,0,0]
  | 26 => [24,18,10,0,0,0]
  | 27 => [24,17,9,0,0,0]
  | 28 => [72,16,8,0,0,0]
  | 29 => [19,16,7,0,0,0]
  | 30 => [18,16,6,0,0,0]
  | 31 => [17,16,5,0,0,0]
  | 32 => [16,16,4,0,0,0]
  | 33 => [16,16,3,0,0,0]
  | 34 => [16,16,2,0,0,0]
  | 35 => [16,16,1,0,0,0]
  | 36 => [64,64,0,0,0,0]
  | 37 => [11,7,0,0,0,0]
  | 38 => [10,6,0,0,0,0]
  | 39 => [9,5,0,0,0,0]
  | 40 => [8,4,0,0,0,0]
  | 41 => [8,3,0,0,0,0]
  | 42 => [8,2,0,0,0,0]
  | 43 => [8,1,0,0,0,0]
  | 44 => [56,0,0,0,0,0]
  | 45 => [3,0,0,0,0,0]
  | 46 => [2,0,0,0,0,0]
  | 47 => [1,0,0,0,0,0]
  | 48 => [0,0,0,0,0,0]
  | 49 => [0,0,0,0,0,0]
  | 50 => [0,0,0,0,0,0]
  | 51 => [0,0,0,0,0,0]
  | _ => []

def point (c j : Nat) := ((sample c)[j-2]?).getD 0

def Regular (f : Row) := ∃ c : Nat, c≤51 ∧ ∀ i, i≤255 → f.m i-f.m 0=((i:Int)+c)/52

set_option maxHeartbeats 2500000 in
theorem Regular.taps (h : Regular f) : Taps f 2 := by
  obtain ⟨c,k,q⟩ := h
  have test : ∀ c : Fin 52, ∀ j : Fin 8, 2≤j.val →
      edge (point c j) j ∧ (point c j+c.val)/52≠(point c j+2^j.val+c.val)/52 := by decide +kernel
  intro j l u
  obtain ⟨e,m⟩ := test ⟨c,by omega⟩ ⟨j,u⟩ l
  refine ⟨_,e,?_⟩
  intro a _
  change f.m (point c j)=f.m (point c j+2^j) at a
  change (point c j+c)/52≠(point c j+2^j+c)/52 at m
  have := q _ e.1
  have := q _ (Nat.le_trans (Nat.le_add_right _ _) e.1)
  dsimp at *
  omega

theorem regularGrade (h : ∀ i j, i≤255 → j≤255 → R f i-R f j≤51) : Regular f := by
  obtain ⟨i,l,_,p⟩ := extreme (fun _ => True) (R f) (by decide : 0≤255) trivial
  have u := p 0 (by decide) trivial
  have v := h 255 i (by decide) l
  have a := p 255 (by decide) trivial
  have b := h 0 i (by decide) l
  have w : 0≤R f 0-R f i ∧ R f 0-R f i≤51 := by unfold R at *;omega
  refine ⟨(R f 0-R f i).toNat,by omega,?_⟩
  intro j k
  have := p j k trivial
  have := h j i k l
  unfold R at *;omega

#print axioms regularGrade
end RegisterLimit.Readout.Cut
