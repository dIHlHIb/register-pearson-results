import BucketTail
import BucketMoment

/-! A move to half-size buckets changes the cubic readout on exactly
    one parity-filtered diagonal. All positions inside a bucket use the
    same diagonal, and the polynomial needs only local remainders. -/
namespace DyadicStep
open BucketTail

theorem halves (h i : Nat) : i/h=2*(i/(2*h))+(i/h)%2 := by
  rw [Nat.mul_comm 2 h,←Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod (i/h) 2).symm

theorem even (h k i j : Nat) (_hp : 0<h) (left : k/h=2*(k/(2*h))) :
    approx h k i j-approx (2*h) k i j =
      (if 0<k/(2*h) ∧ i/(2*h)+j/(2*h)=k/(2*h)-1 ∧ i/h%2=1 ∧ j/h%2=1
        then -poly ((k:Int)-i-j) else 0) := by
  have hi := halves h i
  have hj := halves h j
  unfold approx
  split <;> split <;> split <;> omega

theorem odd (h k i j : Nat) (_hp : 0<h) (right : k/h=2*(k/(2*h))+1) :
    approx h k i j-approx (2*h) k i j =
      (if i/(2*h)+j/(2*h)=k/(2*h) ∧ i/h%2=0 ∧ j/h%2=0
        then poly ((k:Int)-i-j) else 0) := by
  have hi := halves h i
  have hj := halves h j
  unfold approx
  split <;> split <;> split <;> omega

theorem nested (h k i j : Nat) (_hp : 0<h) (active : fee h k i j=1) :
    fee (2*h) k i j=1 := by
  have hi := halves h i
  have hj := halves h j
  have hk := halves h k
  unfold fee at *
  split at active <;> split <;> omega

theorem diagonal (h k i j : Nat) (_hp : 0<h)
    (changed : approx h k i j ≠ approx (2*h) k i j) :
    i/h+j/h=2*(k/(2*h)) ∧ i/h%2=j/h%2 ∧ i/h%2≠k/h%2 := by
  have hi := halves h i
  have hj := halves h j
  have hk := halves h k
  unfold approx at changed
  split at changed <;> split at changed <;> omega

theorem recenter (h k i j : Nat) (_hp : 0<h)
    (row : i/h+j/h=2*(k/(2*h))) :
    (k:Int)-i-j=(((k%(2*h)):Nat):Int)-(i%h:Nat)-(j%h:Nat) := by
  have eq := congrArg (fun z => h*z) row
  dsimp only at eq
  rw [Nat.mul_add,←Nat.mul_assoc h 2,Nat.mul_comm h 2] at eq
  have hi := Nat.div_add_mod i h
  have hj := Nat.div_add_mod j h
  have hk := Nat.div_add_mod k (2*h)
  omega

theorem localize (h k i j : Nat) (hp : 0<h)
    (changed : approx h k i j ≠ approx (2*h) k i j) :
    i/h+j/h=2*(k/(2*h)) ∧ fee h k i j=1 ∧ fee (2*h) k i j=1 ∧
      poly ((k:Int)-i-j)=poly (((k%(2*h):Nat):Int)-(i%h:Nat)-(j%h:Nat)) := by
  have row := (diagonal h k i j hp changed).1
  have hk := halves h k
  have active : fee h k i j=1 := if_pos (by omega)
  exact ⟨row,active,nested h k i j hp active,congrArg poly (recenter h k i j hp row)⟩

theorem radius (h r x y : Nat) (hx : x<h) (hy : y<h) (hr : r<2*h) :
    (poly ((r:Int)-x-y)).natAbs ≤ (2*h)^3 := by
  apply Nat.le_trans (polyBound _ (2*h) (by omega))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

def correction (h k i j : Nat) : Int :=
  if i/h+j/h=2*(k/(2*h)) ∧ i/h%2≠k/h%2 then
    let z := poly (((k%(2*h):Nat):Int)-(i%h:Nat)-(j%h:Nat))
    if k/h%2=0 then -z else z
  else 0

theorem update (h k i j : Nat) (hp : 0<h) :
    approx h k i j=approx (2*h) k i j+correction h k i j := by
  have hi := halves h i
  have hj := halves h j
  have hk := halves h k
  unfold correction
  by_cases row : i/h+j/h=2*(k/(2*h))
  · rw [←recenter h k i j hp row]
    unfold approx
    dsimp only
    split <;> split <;> split <;> try split
    all_goals omega
  · have same : approx h k i j=approx (2*h) k i j :=
      Classical.byContradiction (fun bad => row (diagonal h k i j hp bad).1)
    rw [same,if_neg (by omega),Int.add_zero]

theorem correctionBound (h k i j : Nat) (hp : 0<h) :
    (correction h k i j).natAbs≤(2*h)^3 := by
  have bound := radius h _ _ _ (Nat.mod_lt i hp) (Nat.mod_lt j hp)
    (Nat.mod_lt k (by omega))
  unfold correction
  split
  · dsimp only
    split <;> simpa only [Int.natAbs_neg] using bound
  · simp

private theorem distribute (xs : List Event) (f g : Event → Int) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem weightedUpdate (h k : Nat) (xs ys : List Event) (hp : 0<h) :
    weighted (approx h k) xs ys =
      weighted (approx (2*h) k) xs ys + weighted (correction h k) xs ys := by
  have rule : approx h k = fun i j => approx (2*h) k i j+correction h k i j :=
    funext (fun i => funext (fun j => update h k i j hp))
  unfold weighted
  rw [rule]
  simp only [Int.mul_add,distribute]

private theorem mono (xs : List Event) (f g : Event → Nat) (le : ∀ x, f x≤g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le x) ih

theorem massMono (h k : Nat) (xs ys : List Event) (hp : 0<h) :
    mass h k xs ys ≤ mass (2*h) k xs ys := by
  unfold mass
  apply mono
  intro x
  apply mono
  intro y
  apply Nat.mul_le_mul_left
  by_cases active : fee h k x.1 y.1=1
  · rw [nested h k x.1 y.1 hp active,active]; omega
  · have z : fee h k x.1 y.1=0 := by
      unfold fee at active ⊢
      split at active
      · contradiction
      · rename_i no; exact if_neg no
    rw [z]
    exact Nat.zero_le _

#print axioms weightedUpdate
#print axioms massMono
#print axioms even
#print axioms odd
#print axioms nested
#print axioms diagonal
#print axioms recenter
#print axioms localize
#print axioms radius
#print axioms update
#print axioms correctionBound
end DyadicStep
