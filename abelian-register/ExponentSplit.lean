import BankInput
namespace RegisterLimit
variable {a b c d : Nat}
theorem natMaximum (P : Nat → Prop) (m : Nat) (h : ∀ n, P n → n≤m)
    (e : ∃ n, P n) : ∃ n, P n ∧ ∀ j, P j → j≤n := by
  obtain ⟨i,p⟩ := e
  obtain ⟨k,⟨n,w,r⟩,mn⟩ := RegisterLower.least (fun k => ∃ n, P n ∧ k+n=m)
    (m-i) ⟨_,p,by have := h i p;omega⟩
  refine ⟨n,w,?_⟩
  intro j g
  have t := h j g
  have := mn (m-j) ⟨j,g,by omega⟩
  omega

theorem cancelDiv (e : Nat.gcd a b=1) (h : a∣c*b) : a∣c := by
  have t := Nat.dvd_gcd (Nat.dvd_mul_left a c) h
  rwa [Nat.gcd_mul_left,e,Nat.mul_one] at t

theorem factorClean (e : Nat.gcd a c=1) (f : Nat.gcd b c=1) :
    Nat.gcd (a*b) c=1 := by
  let g := Nat.gcd (a*b) c
  have u : g∣c := Nat.gcd_dvd_right _ _
  have v : Nat.gcd g b=1 := by
    rw [←Nat.dvd_one]
    have t := Nat.dvd_gcd (Nat.gcd_dvd_right g b) (Nat.dvd_trans (Nat.gcd_dvd_left g b) u)
    rwa [f] at t
  have t := Nat.dvd_gcd (cancelDiv v (Nat.gcd_dvd_left (a*b) c)) u
  rw [e] at t
  exact Nat.dvd_one.mp t

theorem chooseSplit (p : 0<d) (e : Nat.gcd a b=1) :
    ∃ c v, d=c*v ∧ Nat.gcd (c*a) (v*b)=1 := by
  let P := fun i => i∣d ∧ Nat.gcd (i*a) b=1
  obtain ⟨c,⟨f,h⟩,mx⟩ := natMaximum P d
    (fun _ j => Nat.le_of_dvd p j.1) ⟨1,Nat.one_dvd _,by simpa using e⟩
  obtain ⟨v,hv⟩ := f
  have cp : 0<c := by by_cases w : c=0; · rw [w,Nat.zero_mul] at hv;omega
                      omega
  let z := Nat.gcd (c*a) v
  have u : z∣c*a := Nat.gcd_dvd_left _ _
  have v' : z∣v := Nat.gcd_dvd_right _ _
  have hz : 0<z := Nat.gcd_pos_of_pos_right _ (by
    by_cases w : v=0
    · rw [w,Nat.mul_zero] at hv;omega
    omega)
  have good : Nat.gcd z b=1 := by
    have m := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left z b) u) (Nat.gcd_dvd_right z b)
    rw [h] at m;exact Nat.dvd_one.mp m
  have t := mx (c*z) ⟨by rw [hv];exact Nat.mul_dvd_mul_left _ v',
    by rw [Nat.mul_right_comm];exact factorClean h good⟩
  have hi : z≤1 := Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_one]) cp
  have low : Nat.gcd v (c*a)=1 := by rw [Nat.gcd_comm]; change z=1;omega
  refine ⟨c,v,hv,?_⟩
  rw [Nat.gcd_comm]
  exact factorClean low (by rwa [Nat.gcd_comm])

theorem twoFactors (ha : 0<a) (hb : 0<b) :
    ∃ u v j, u∣a ∧ v∣b ∧ Nat.gcd u v=1 ∧ u*v=a*j ∧ 0<j ∧ (j=1 → b∣a) := by
  let d := Nat.gcd a b
  have hp : 0<d := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨r,hr⟩ := (show d∣a from Nat.gcd_dvd_left _ _)
  obtain ⟨s,hs⟩ := (show d∣b from Nat.gcd_dvd_right _ _)
  have e : Nat.gcd r s=1 := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [←Nat.gcd_mul_left,←hr,←hs,Nat.mul_one]
  obtain ⟨c,v,hv,gg⟩ := chooseSplit hp e
  refine ⟨c*r,v*s,s,?_,?_,gg,?_,?_,?_⟩
  · exact ⟨v,by rw [hr,hv];ac_rfl⟩
  · exact ⟨c,by rw [hs,hv];ac_rfl⟩
  · rw [hr,hv];ac_rfl
  · by_cases g : s=0
    · rw [g,Nat.mul_zero] at hs;omega
    omega
  intro f
  rw [hs,f,Nat.mul_one];exact Nat.gcd_dvd_left _ _
#print axioms twoFactors
end RegisterLimit
