import DyadicStep

/-! Each hash estimate is a superset sum. The absolute mass of the
    surplus bounds the signed polynomial error, independently of any
    distributional assumption about the hashing procedure. -/
namespace DyadicNoise
open BucketTail (Event poly weighted approx)

abbrev Mask := Nat → Nat → Bool

def kernel (h k i j : Nat) : Int :=
  poly (((k%(2*h):Nat):Int)-(i%h:Nat)-(j%h:Nat))

def estimate (h k : Nat) (xs ys : List Event) (m : Mask) : Int :=
  weighted (fun i j => if m i j then kernel h k i j else 0) xs ys

def mass (xs ys : List Event) (m : Mask) : Nat :=
  (xs.map (fun x => (ys.map (fun y =>
    if m x.1 y.1 then (x.2*y.2).natAbs else 0)).sum)).sum

private theorem sumError (l : List Event) (f g : Event → Int) (u v : Event → Nat) (R : Nat)
    (each : ∀ x, u x≤v x ∧ (g x-f x).natAbs≤(v x-u x)*R) :
    (l.map u).sum≤(l.map v).sum ∧
    ((l.map g).sum-(l.map f).sum).natAbs≤((l.map v).sum-(l.map u).sum)*R := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨le,one⟩ := each x
    obtain ⟨les,many⟩ := ih
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    rw [show g x+(l.map g).sum-(f x+(l.map f).sum) =
      (g x-f x)+((l.map g).sum-(l.map f).sum) by omega,
      show v x+(l.map v).sum-(u x+(l.map u).sum)=
      (v x-u x)+((l.map v).sum-(l.map u).sum) by omega,Nat.add_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add one many)

theorem pollution (h k : Nat) (xs ys : List Event) (truth hit : Mask) (hp : 0<h)
    (subset : ∀ i j, truth i j=true → hit i j=true) :
    mass xs ys truth≤mass xs ys hit ∧
    (estimate h k xs ys hit-estimate h k xs ys truth).natAbs≤
      (mass xs ys hit-mass xs ys truth)*(2*h)^3 := by
  unfold mass estimate weighted
  apply sumError
  intro x
  apply sumError
  intro y
  by_cases yes : truth x.1 y.1=true
  · simp [yes,subset _ _ yes]
  by_cases collision : hit x.1 y.1=true
  · simp only [if_neg yes,if_pos collision,Int.mul_zero,Int.sub_zero,Nat.sub_zero,
      Nat.zero_le,true_and,Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (DyadicStep.radius _ _ _ _
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (Nat.mod_lt _ (by omega)))
  simp [yes,collision]

/-- Correct parity and the exact child diagonal. -/
def exactMask (h k : Nat) : Mask := fun i j =>
  decide (i/h+j/h=2*(k/(2*h)) ∧ i/h%2≠k/h%2)

/-- A modular query on the parent diagonal, with both child parities
    checked. The modulus can be chosen independently on every layer. -/
def hashMask (h k p : Nat) : Mask := fun i j =>
  decide ((i/h+j/h)%p=(2*(k/(2*h)))%p ∧ i/h%2≠k/h%2 ∧ j/h%2≠k/h%2)

theorem included (h k p i j : Nat) :
    exactMask h k i j=true → hashMask h k p i j=true := by
  simp only [exactMask,hashMask,decide_eq_true_eq]
  rintro ⟨eq,off⟩
  have parity (a b c : Nat) (e : a+b=2*c) : a%2=b%2 := by omega
  exact ⟨congrArg (·%p) eq,off,by rwa [←parity _ _ _ eq]⟩

def orient (h k : Nat) (z : Int) : Int := if k/h%2=0 then -z else z

private theorem negSum (l : List Event) (f : Event → Int) :
    (l.map (fun x => -(f x))).sum= -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem corrected (h k : Nat) (xs ys : List Event) :
    weighted (DyadicStep.correction h k) xs ys=
      orient h k (estimate h k xs ys (exactMask h k)) := by
  unfold orient estimate weighted
  by_cases even : k/h%2=0
  · rw [if_pos even,←negSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [←negSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    simp only [DyadicStep.correction,exactMask,kernel,decide_eq_true_eq,if_pos even]
    split <;> simp [Int.mul_neg]
  · simp only [DyadicStep.correction,exactMask,kernel,decide_eq_true_eq,if_neg even]

theorem update (h k : Nat) (xs ys : List Event) (m : Mask) (hp : 0<h)
    (subset : ∀ i j, exactMask h k i j=true → m i j=true) :
    (weighted (approx h k) xs ys -
      (weighted (approx (2*h) k) xs ys + orient h k (estimate h k xs ys m))).natAbs ≤
      (mass xs ys m-mass xs ys (exactMask h k))*(2*h)^3 := by
  have b := (pollution h k xs ys _ _ hp subset).2
  rw [DyadicStep.weightedUpdate _ _ _ _ hp,corrected]
  unfold orient
  split <;> omega

/-- Subtract all uncertified parent mass to obtain a safe child floor.
    Natural subtraction automatically clips negative values to zero. -/
theorem propagate {m u l b c : Nat} (lo : l≤m) (top : m≤u)
    (upper : b≤c) (part : c-b≤u-m) :
    c-(u-l)≤b ∧ b≤c := by omega

theorem certified (h k : Nat) (xs ys : List Event) (m : Mask) (hp : 0<h)
    (subset : ∀ i j, exactMask h k i j=true → m i j=true)
    {actual high low : Nat} (lo : low≤actual) (top : actual≤high)
    (part : mass xs ys m-mass xs ys (exactMask h k)≤high-actual) :
    let c := mass xs ys m
    let b := mass xs ys (exactMask h k)
    c-(high-low)≤b ∧ b≤c ∧
      (weighted (approx h k) xs ys -
        (weighted (approx (2*h) k) xs ys + orient h k (estimate h k xs ys m))).natAbs ≤
        (high-low)*(2*h)^3 := by
  obtain ⟨a,b⟩ := propagate lo top (pollution h k xs ys _ _ hp subset).1 part
  exact ⟨a,b,Nat.le_trans (update h k xs ys m hp subset) (Nat.mul_le_mul_right _ (by omega))⟩

#print axioms pollution
#print axioms included
#print axioms corrected
#print axioms update
#print axioms propagate
#print axioms certified
end DyadicNoise
