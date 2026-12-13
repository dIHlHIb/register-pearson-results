import Register

namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

def mul (d : G) : Nat → G
  | 0 => 0
  | k+1 => d + mul d k

structure RowN (N : Nat) (G : Type) [Group G] where
  f : Nat → G
  r : Nat
  base : G
  lo : Nat
  hi : Nat
  fit : hi ≤ N
  len : hi = lo + r
  eq : f hi = base + f lo
  sep : ∀ x y, x ≤ N → y + r < x → f x ≠ f y
  peak : ∀ x y, x ≤ N → y + r < x → f x ≠ base + f y
  strong : base ≠ 0 → ∀ x y, x ≤ N → y + r ≤ x → f x ≠ f y

abbrev Row (G : Type) [Group G] := RowN 255 G

def Step (a : RowN N G) (d : G) (x y : Nat) :=
  x ≤ N ∧ y ≤ N ∧ a.f x = d + (a.base + a.f y)

def B (a : RowN N G) (d : G) :=
  d = 0 ∨ ∃ x y, Step a d x y ∧ y + a.r < x

noncomputable def q (a : RowN N G) := card (B a) - 1

def Tight (a : Row G) := a.r + 3 * q a = 52
def Pair (a b : RowN N G) := card (plus (B a) (B b)) ≤ q a + q b + 1

def Straight (a : RowN N G) (d : G) :=
  (∀ x, B a x ↔ ∃ j, j ≤ q a ∧ x = mul d j) ∧
  (∃ x y, Step a (-d) x y ∧ y ≤ x + 1) ∧
  a.f (a.r+1) = d + a.f 0

inductive Path : List (RowN N G) → G → Nat → Nat → Prop
  | nil : Path [] 0 0 0
  | cons {a : RowN N G} {l : List (RowN N G)} {g d : G} {u v x y : Nat}
      (h : Step a d x y) (p : Path l g u v) : Path (a::l) (d+g) (x+u) (y+v)

inductive Trail : List (RowN N G) → G → Nat → Prop
  | nil : Trail [] 0 0
  | skip {a : RowN N G} {l : List (RowN N G)} {g : G} {k : Nat}
      (p : Trail l g k) : Trail (a::l) g k
  | take {a : RowN N G} {l : List (RowN N G)} {g d : G} {k : Nat}
      (h : B a d) (ne : d ≠ 0) (p : Trail l g k) : Trail (a::l) (d+g) (k+1)

def Safe (l : List (RowN N G)) := ∀ k, Trail l 0 k → k = 0
def Reach (l : List (RowN N G)) (g : G) := ∃ k, Trail l g k

def total (f : RowN N G → Nat) (l : List (RowN N G)) := (l.map f).sum

def Valid (l : List (RowN N G)) (D : Nat) := ∀ u v, Path l 0 u v → u ≤ v + 2*D

end Slope
