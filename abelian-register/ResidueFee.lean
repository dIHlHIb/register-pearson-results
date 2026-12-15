import ResidueMove
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Fits extend extend_msg Code msg)
open Counting (count)
variable {t D L d N C P : Nat}


theorem extractExtra (ax : Axes g h) (hh : h+h=0) (p : Paid g h w L d F)
    (one : F 0=true) (kind : Level w) {e : Nat → G} (fail : Allowed g h w e r) :
    ∃ i A, Lives e 255 (91+r-10*i) F A ∧ Paid g h w L (d+i) A ∧ A 0=true := by
  let R (i : Nat) := ∃ A, Lives e 255 (91+r-10*i) F A ∧
    Paid g h w L (d+(i+1)) (plusV F A) ∧ A 0=true
  have app := bonusApprox ax hh p kind fail
  have endR : R L := by
    obtain ⟨A,l,u⟩ := app L
    refine ⟨A,l,u,?_⟩
    have z : plusV F A=nilV := u.1 0 (by omega)
    rwa [←eqV z]
  obtain ⟨i,⟨A,l,u,a⟩,best⟩ := RegisterLower.least R L endR
  cases i with
  | zero =>
    have t := (p.plus (u.weaken (show d≤d+(0+1) by omega)))
    rw [←vassoc,cancelV,nv] at t
    exact ⟨0,A,l,t,a⟩
  | succ i =>
    obtain ⟨B,r,q⟩ := app i
    have v := (u.weaken (show d+(i+1)≤d+(i+1+1) by omega)).plus q
    rw [vshuffle,cancelV,nv] at v
    have no : B 0=false := Bool.eq_false_iff.mpr (fun x => by
      have := best i ⟨B,r,q,x⟩;omega)
    exact ⟨i+1,plusV A B,l.plus (r.weaken (by omega)),v,by simp [plusV,a,no]⟩

open Classical

theorem bestExtra (g h : G) (w : Nat) (e : Nat → G) :
    ∃ n, Allowed g h w e n ∧ ∀ k, Allowed g h w e k → k≤n := by
  let P (n : Nat) := Allowed g h w e (10-n)
  obtain ⟨n,p,q⟩ := RegisterLower.least P 10 (show Allowed g h w e (10-10) from .inl rfl)
  refine ⟨10-n,p,?_⟩
  intro k u
  have b : k≤10 := by
    rcases u with rfl|⟨b,_⟩
    · omega
    unfold quota at b;split at b;omega;split at b <;> omega
  have := q (10-k) (by unfold P;rw [show 10-(10-k)=k by omega];exact u)
  omega

noncomputable def extra (g h : G) (w : Nat) (e : Nat → G) := Classical.choose (bestExtra g h w e)

theorem extraBound {e : Nat → G} (u : Allowed g h w e r) : r≤extra g h w e :=
  (choose_spec (bestExtra g h w e)).2 r u

noncomputable def misses (g h : G) (w : Nat) (e : Code G) : Nat → Nat
  | 0 => 0
  | t+1 => misses g h w e t+extra g h w (e t)

theorem priceRow (ax : Axes g h) (hh : h+h=0) (p : Paid g h w L d F)
    (one : F 0=true) (kind : Level w) (e : Nat → G) :
    ∃ i A, Lives e 255 (91+extra g h w e-10*i) F A ∧ Paid g h w L (d+i) A ∧ A 0=true :=
  extractExtra ax hh p one kind (choose_spec (bestExtra g h w e)).1
#print axioms priceRow
end RegisterLimit.Weighted
