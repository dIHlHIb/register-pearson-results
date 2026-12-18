import TapByte
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
open RegisterLower (Fits least)
variable {w : Nat → Mask} {dec : Dual J → Nat} {a b : Nat}

def replaceAt (x : Inputs) (i a : Nat) : Inputs := fun j => if j=i then a else x j

def profile (t : Nat) (e : Code (Dual J)) (dec : Dual J → Nat) (i a : Nat)
    (x : {x : Inputs // Fits t 255 x}) := dec (msg t e (replaceAt x.val i a))

theorem replaced (h : Fits t 255 x) (l : a≤255) : Fits t 255 (replaceAt x i a) := by
  intro j v
  unfold replaceAt;split;exact l;exact h _ v

theorem bitProfile (u : Reads t w e dec) (i : Nat) : LocalBits (w i) (profile t e dec i) := by
  intro a b p q z
  funext x
  apply u _ _ (replaced x.property p) (replaced x.property q)
  intro j _
  by_cases h : j=i
  · subst j;simpa [replaceAt] using z
  simp only [replaceAt,if_neg h];intro _ _ _;rfl

theorem coarsen (u : Reads t w e dec) (fit : Register.Works t 255 D e dec) :
    ∃ f : Code (Dual J), Register.Works t 255 D f dec ∧ (∀ i, LocalBits (w i) (f i)) ∧
      ∀ i a b, a≤255 → b≤255 → profile t e dec i a=profile t e dec i b → f i a=f i b := by
  let part (i x y : Nat) := y≤255 ∧ profile t e dec i x=profile t e dec i y
  have pick (i x : Nat) : ∃ y, x≤255 → part i x y ∧ ∀ z, part i x z → y≤z := by
    by_cases h : x≤255
    · obtain ⟨y,f,g⟩ := least (part i x) x ⟨h,rfl⟩
      exact ⟨y,fun _ => ⟨f,g⟩⟩
    exact ⟨x,fun p => (h p).elim⟩
  let v := fun i x => (pick i x).choose
  have info (i x : Nat) (hx : x≤255) : part i x (v i x) ∧ ∀ z, part i x z → v i x≤z :=
    (pick i x).choose_spec hx
  have c (i a b : Nat) (p : a≤255) (q : b≤255) (z : profile t e dec i a=profile t e dec i b) :
      e i (v i a)=e i (v i b) := by
    have f := info i a p
    have g := info i b q
    exact congrArg (e i) (Nat.le_antisymm (f.2 _ ⟨g.1.1,z.trans g.1.2⟩)
      (g.2 _ ⟨f.1.1,z.symm.trans f.1.2⟩))
  refine ⟨fun i x => e i (v i x),?_,fun i a b p q z => c i a b p q (bitProfile u i _ _ p q z),c⟩
  intro x hx
  let y (n : Nat) : Inputs := fun j => if j<n then v j (x j) else x j
  have ok (n : Nat) : Fits t 255 (y n) := by
    intro j l
    unfold y;split;exact (info _ _ (hx _ l)).1.1;exact hx _ l
  have rep (n : Nat) (h : n≤t) : dec (msg t e x)=dec (msg t e (y n)) := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      have A := congrFun (info n _ (hx n h)).1.2 ⟨y n,ok n⟩
      have U : replaceAt (y n) n (x n)=y n := by
        funext j;by_cases r : j=n <;> simp [replaceAt,y,r]
      have V : replaceAt (y n) n (v n (x n))=y (n+1) := by
        funext j;by_cases r : j=n
        · simp [replaceAt,y,r]
        simp [replaceAt,y,r,show j<n+1 ↔ j<n by omega]
      exact (ih (by omega)).trans (by change dec (msg t e (replaceAt (y n) n (x n)))=dec (msg t e (replaceAt (y n) n (v n (x n)))) at A; rwa [U,V] at A)
  have G (n : Nat) (h : n≤t) : msg n e (y t)=msg n (fun i a => e i (v i a)) x := by
    unfold msg
    induction n with
    | zero => rfl
    | succ n ih => rw [RegisterLower.accum,RegisterLower.accum,ih (by omega),show y t n=v n (x n) by unfold y;rw [if_pos (show n<t from h)]]
  have g := fit x hx
  rw [rep t (by omega),G t (by omega)] at g
  exact g

#print axioms coarsen
end RegisterLimit.Binary
