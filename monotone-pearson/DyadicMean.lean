import DyadicRoutes
import BucketBudget

/-! Finite weighted averaging over the multipliers. Adding the eight
    route estimates costs only their sum; no joint independence is needed. -/
namespace DyadicMean
open DyadicRoutes BucketTail BucketBudget
variable {D M h k : Nat}

def extra (draws : List Nat) (f : Nat → Nat) (base : Nat) :=
  (draws.map (fun a => f a-base)).sum

private theorem collect {α : Type} (draws : List Nat) (l : List α)
    (f : α → Nat → Nat) (base bound : α → Nat)
    (each : ∀ x∈l, extra draws (f x) (base x)*M ≤ bound x) :
    extra draws (fun a => (l.map (fun i => f i a)).sum) (l.map base).sum*M ≤
      (l.map bound).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]
           unfold extra
           have zero (xs : List Nat) : (xs.map (fun _ => (0:Nat)-0)).sum=0 := by
             induction xs with
             | nil => rfl
             | cons n xs ih => simp [ih]
           rw [zero,Nat.zero_mul]
           exact Nat.le_refl _
  | cons x l ih =>
    have head := each x (by simp)
    have tail := ih (fun i hi => each i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons]
    apply Nat.le_trans _ (Nat.add_le_add head tail)
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    clear head tail ih each
    unfold extra
    induction draws with
    | nil => exact Nat.le_refl _
    | cons a draws arm =>
      simp only [List.map_cons,List.sum_cons] at arm ⊢
      omega

private theorem filterCharge (l : List Nat) (f : Nat → Bool) (weight : Nat) :
    extra l (fun a => if f a then weight else 0) 0=(l.filter f).length*weight := by
  unfold extra
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,Nat.sub_zero] at *
    split <;> simp_all [Nat.succ_mul,Nat.add_comm]

private theorem listScale (l : List Event) (c : Nat) :
    (l.map (fun x => x.2.natAbs*c)).sum=sumAbs l*c := by
  induction l with
  | nil => simp [sumAbs]
  | cons x l ih => simp only [sumAbs,List.map_cons,List.sum_cons,Nat.add_mul] at *; omega

def collisions (draws : List Nat) (D M : Nat) :=
  ∀ i j t : Nat, i+j<M*D → t<M*D → i+j≠t →
    M*(draws.filter (fun a => hashed a D M i j t)).length≤4*draws.length

theorem route (draws : List Nat) (xs ys : List Event) (q : Route)
    (odds : collisions draws D M)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (target : k/(2*h)<M*D) :
    extra draws (fun a => DyadicNoise.mass xs ys (probe h k (hashed a D M) q))
      (DyadicNoise.mass xs ys (probe h k direct q))*M ≤
      sumAbs xs*(sumAbs ys*(4*draws.length)) := by
  let F := fun x y : Event => fun z : Query =>
    if probe h k z q x.1 y.1 then (x.2*y.2).natAbs else 0
  rw [←listScale]
  apply collect draws xs
    (fun x a => (ys.map (fun y => F x y (hashed a D M))).sum)
    (fun x => (ys.map (fun y => F x y direct)).sum)
  intro x hx
  rw [Nat.mul_left_comm,←listScale]
  apply collect draws ys (fun y a => F x y (hashed a D M)) (fun y => F x y direct)
  intro y hy
  by_cases ok : q.1≤k/(2*h) ∧ x.1/h%2=q.2.1 ∧ y.1/h%2=q.2.2
  · simp only [F,probe,decide_eq_true ok,Bool.true_and,direct]
    by_cases hit : x.1/(2*h)+y.1/(2*h)=k/(2*h)-q.1
    · simp only [hit,decide_true,ite_true]
      have none (l : List Nat) (f : Nat → Bool) (w : Nat) :
          extra l (fun a => if f a then w else 0) w=0 := by
        unfold extra
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.map_cons,List.sum_cons,ih]
          split <;> omega
      rw [none,Nat.zero_mul]
      omega
    · rw [if_neg (by simpa using hit),filterCharge,Int.natAbs_mul]
      have bound := odds _ _ _ (size x hx y hy) (by omega) hit
      apply Nat.le_trans (Nat.le_of_eq _) (Nat.mul_le_mul_left (y.2.natAbs*x.2.natAbs) bound |> fun t => Nat.le_trans t (Nat.le_of_eq (Nat.mul_assoc ..)))
      ac_rfl
  · have none (l : List Nat) : extra l (fun _ => 0) 0=0 := by
      unfold extra
      induction l with
      | nil => rfl
      | cons a l ih => simp at ih; simp [ih]
    simp only [F,probe,ok,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,none,
      Nat.zero_mul,Nat.zero_le]

def noise (h k D M : Nat) (xs ys : List Event) (a : Nat) :=
  cost h k xs ys (hashed a D M) all - cost h k xs ys direct all

theorem mean (draws : List Nat) (xs ys : List Event) {r s : Nat}
    (odds : collisions draws D M)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (target : k/(2*h)<M*D)
    (left : sumAbs xs ≤ 4*r) (right : sumAbs ys ≤ 4*s) :
    (draws.map (noise h k D M xs ys)).sum*M≤128*(r+s)^2*draws.length := by
  let K := sumAbs xs*(sumAbs ys*(4*draws.length))
  have bound := collect (M:=M) draws routes
    (fun q a => DyadicNoise.mass xs ys (probe h k (hashed a D M) q))
    (fun q => DyadicNoise.mass xs ys (probe h k direct q))
    (fun _ => K) (fun q _ => route draws xs ys q odds size target)
  have rel : (draws.map (noise h k D M xs ys)).sum*M≤8*K := by
    simp only [noise,cost,all,ite_true]
    have sum : (routes.map (fun _ => K)).sum=8*K := by
      simp only [routes,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega
    rw [sum] at bound
    exact bound
  have xy : 4*(r*s)≤(r+s)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm s r]
    rcases Nat.le_total r s with lo|lo
    · have b := Nat.mul_le_mul lo lo
      have z := Nat.mul_le_mul_left r lo
      have a := Nat.mul_le_mul_left (s-r) lo
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm s r] at a
      have y := Nat.mul_le_mul_right s lo
      omega
    · have a := Nat.mul_le_mul_left (r-s) lo
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm s r] at a
      have z := Nat.mul_le_mul_right r lo
      rw [Nat.mul_comm s r] at z
      have y := Nat.mul_le_mul_left s lo
      rw [Nat.mul_comm s r] at y
      omega
  apply Nat.le_trans rel
  calc
    _ ≤ 8*(4*r*(4*s*(4*draws.length))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul left (Nat.mul_le_mul_right _ right))
    _ = 128*(4*(r*s))*draws.length := by change _=(8*4*4)*(4*(r*s))*_; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ xy)

#print axioms route
#print axioms mean
end DyadicMean
