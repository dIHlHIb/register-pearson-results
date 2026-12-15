import Flow
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

theorem integrated (h : Safe s (w+a) (w+b)) (len : s.length=w+t)
    (ab : a≤b) (small : t≤a+b) (ww : 2≤w) :
    (min t a+1)*(min t a+2) + 2*((t-a)*(a+1)) ≤
      2*mass s (w+a) (w+b) + (t-b)*(t-b-1) := by
  induction t generalizing s with
  | zero =>
    have z := width h (by omega)
    have z' := sumLE (P:=ends (Edge s (w+a) (w+b))) (Q:=Edge s (w+a) (w+b))
      (n:=s.length) (fun _ _ x => x.1)
    simp only [Nat.zero_min,Nat.zero_sub,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    unfold mass;omega
  | succ t ih =>
    cases s with
    | nil => simp at len;omega
    | cons g s =>
      rw [List.length_cons] at len
      have p := safePrev h (by rw [List.length_cons];omega)
      specialize ih p (by omega) (by omega)
      by_cases early : t<a
      · have z := initial h (by omega) (by omega)
        rw [Nat.min_eq_left (by omega : t≤a),Nat.sub_eq_zero_of_le (by omega : t≤a),
          Nat.sub_eq_zero_of_le (by omega : t≤b)] at ih
        rw [Nat.min_eq_left (by omega : t+1≤a),Nat.sub_eq_zero_of_le (by omega : t+1≤a),
          Nat.sub_eq_zero_of_le (by omega : t+1≤b)]
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.zero_mul,Nat.mul_zero] at ih ⊢
        omega
      have z := flow g p (by omega)
      rw [Nat.min_eq_right (by omega : a≤t)] at ih
      rw [Nat.min_eq_right (by omega : a≤t+1),show t+1-a=t-a+1 by omega,Nat.add_mul (t-a),Nat.one_mul]
      by_cases late : b≤t
      · have delta : (t+1-b)*(t+1-b-1) = (t-b)*(t-b-1) + 2*(t-b) := by
          rw [show t+1-b=t-b+1 by omega,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
          cases t-b with
          | zero => simp
          | succ n => simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one];omega
        rw [delta];omega
      rw [Nat.sub_eq_zero_of_le (by omega : t≤b)] at ih
      rw [Nat.sub_eq_zero_of_le (by omega : t+1≤b)]
      omega

theorem necessary (ok : Solves s (w+a) (w+b)) (len : s.length+2=w+a+(w+b))
    (ab : a≤b) (ww : 2≤w) : a*b+a+1≤w := by
  let r := s.take (w-2)
  let f := s.drop (w-2)
  have fr : s=r++f := (List.take_append_drop _ _).symm
  have down (r : List (Gate w)) (h : Safe (r++f) (w+a) (w+b))
      (l : (r++f).length+2≤w+a+(w+b)) : Safe f (w+a) (w+b) := by
    induction r with
    | nil => exact h
    | cons g r ih =>
      apply ih (safePrev h l)
      simp only [List.cons_append,List.length_cons] at l;omega
  have sf := down r (fr ▸ safeLast ok) (by rw [←fr];omega)
  have eq : f.length=w+(a+b) := by simp [f];omega
  have h := integrated sf eq ab (by omega) ww
  have := massMax f (A:=w+a) (B:=w+b) (by omega)
  rw [Nat.min_eq_right (by omega : a≤a+b),Nat.add_sub_cancel_left,Nat.add_sub_cancel] at h
  have sq : a*a=a*(a-1)+a := by
    cases a with
    | zero => rfl
    | succ k => rw [Nat.add_sub_cancel,Nat.mul_succ]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm b a] at h
  omega

#print axioms necessary

end GridCost
