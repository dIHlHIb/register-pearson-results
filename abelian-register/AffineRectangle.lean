import AffineOptimal

/-! At a full rectangle n+1=g(c+1), solve the entire next interval
    of state budgets at once, optimizing over every integer gain. -/
namespace AffineRectangle
open Balanced
variable {t n M g c h k D : Nat}

theorem blend (ht : 0<t) (hk : k≤t) (space : M+k=(c+1)*t+1)
    (n j : Nat) :
    cost t n j M=k*fee n j c+(t-k)*fee n j (c+1) := by
  have len : M-1+k=c*t+t := by rw [Nat.succ_mul] at space; omega
  have eq := attained t n j M ht
  by_cases z : k=0
  · have full : M-1=(c+1)*t := by rw [Nat.succ_mul]; omega
    have cap : (M-1)/t=c+1 := by rw [full,Nat.mul_div_cancel _ ht]
    change cost t n j M+price n j ((M-1)/t)*(M-1)=_ at eq
    rw [cap,full,Nat.mul_add,show price n j (c+1)*((c+1)*t)=t*(price n j (c+1)*(c+1)) by
      ac_rfl] at eq
    simpa [z] using Nat.add_right_cancel eq
  have cap : (M-1)/t=c := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ht,Nat.succ_mul]
      omega
    rw [Nat.le_div_iff_mul_le ht]
    omega
  dsimp only at eq
  rw [cap,Nat.mul_add] at eq
  have bal : price n j c*(M-1)+price n j c*k=t*(price n j c*c)+t*price n j c := by
    rw [←Nat.mul_add,len,Nat.mul_add]
    congr 1 <;> ac_rfl
  have down : fee n j (c+1)≤fee n j c := by unfold fee; rw [Nat.mul_succ j]; omega
  have changeFee : fee n j c=fee n j (c+1)+price n j c := by unfold price; omega
  have q := congrArg (fun v => t*v) changeFee
  have r := congrArg (fun v => k*v) changeFee
  dsimp only at q r
  rw [Nat.mul_add] at q r
  rw [Nat.sub_mul]
  rw [Nat.mul_comm (price n j c) k] at bal
  have := Nat.mul_le_mul_right (fee n j (c+1)) hk
  omega

theorem slope (rect : n+1=g*(c+1))
    (hp : 0<h) (up : h≤g)
    (round : (h-1)*(c+2)<n+1 ∧ n+1≤h*(c+2))
    (j : Nat) :
    let z := min g (max j h)
    z-1+(g-z)*(c+1)≤fee n j c ∧ z-1≤fee n j (c+1) := by
  intro z
  have zg : z≤g := Nat.min_le_left _ _
  have nz := Nat.mul_le_mul_right (c+1) zg
  rw [←rect,Nat.mul_succ z c] at nz
  have zp : 0<z := by unfold z; omega
  constructor
  · unfold fee
    rw [Nat.sub_mul,←rect,Nat.mul_succ z]
    by_cases low : j≤g
    · have b := Nat.mul_le_mul_right c (show j≤z by unfold z; omega)
      omega
    rw [show z=g by unfold z; omega]
    rw [Nat.mul_succ g c] at rect
    omega
  · unfold fee
    by_cases le : h≤j
    · unfold z; omega
    have l := Nat.mul_le_mul_right (c+1) (show j≤h-1 by omega)
    obtain ⟨r,_⟩ := round
    rw [Nat.mul_succ (h-1) (c+1)] at r
    unfold z
    omega

theorem ends (rect : n+1=g*(c+1))
    (pos : 0<h) (small : h≤g) (ceil : n+1≤h*(c+2)) :
    fee n h c=h-1+(g-h)*(c+1) ∧ fee n h (c+1)=h-1 := by
  have le := Nat.mul_le_mul_right (c+1) small
  unfold fee
  rw [Nat.sub_mul,←rect,Nat.mul_succ h c]
  rw [Nat.mul_succ h (c+1),Nat.mul_succ h c] at ceil
  rw [Nat.mul_succ h c,←rect] at le
  omega

theorem line (hk : k≤t) (a b : Nat) :
    k*(a+b*(c+1))+(t-k)*a=t*a+(k*(c+1))*b := by
  rw [Nat.mul_add,Nat.sub_mul,show k*(b*(c+1))=k*(c+1)*b by ac_rfl]
  have := Nat.mul_le_mul_right a hk
  omega

def limit (g h c t k : Nat) := min (t*(g-1)) (t*(h-1)+k*(c+1)*(g-h))

theorem lower (ht : 0<t) (hk : k≤t) (space : M+k=(c+1)*t+1)
    (rect : n+1=g*(c+1)) (hp : 0<h) (up : h≤g)
    (round : (h-1)*(c+2)<n+1 ∧ n+1≤h*(c+2)) (j : Nat) :
    limit g h c t k≤cost t n j M := by
  let z := min g (max j h)
  have hz : h≤z := by unfold z; omega
  have zg : z≤g := Nat.min_le_left _ _
  obtain ⟨a,b⟩ := slope rect hp up round j
  rw [blend ht hk space]
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left k a) (Nat.mul_le_mul_left (t-k) b))
  rw [line hk]
  change limit g h c t k≤t*(z-1)+k*(c+1)*(g-z)
  unfold limit
  by_cases le : t≤k*(c+1)
  · have r := Nat.mul_le_mul_right (g-z) le
    have q := congrArg (fun x => t*x) (show g-1=z-1+(g-z) by omega)
    dsimp only at q
    rw [Nat.mul_add] at q
    omega
  have r := Nat.mul_le_mul_right (z-h) (Nat.le_of_not_le le)
  have q := congrArg (fun x => t*x) (show z-1=h-1+(z-h) by omega)
  have s := congrArg (fun x => k*(c+1)*x) (show g-h=(z-h)+(g-z) by omega)
  dsimp only at q s
  rw [Nat.mul_add] at q
  rw [Nat.mul_add (k*(c+1))] at s
  omega

theorem upper (ht : 0<t) (hk : k≤t) (space : M+k=(c+1)*t+1)
    (rect : n+1=g*(c+1)) (hp : 0<h) (up : h≤g)
    (round : n+1≤h*(c+2)) :
    cost t n h M=t*(h-1)+k*(c+1)*(g-h) := by
  obtain ⟨x,y⟩ := ends rect hp up round
  rw [blend ht hk space,x,y,line hk]

def Possible (t n D M : Nat) := ∃ (j : Nat), ∃ enc b,
  DetUpper.Works t n D M enc (fun y => j*y+b)

theorem frontier (ht : 0<t) (hk : k≤t) (space : M+k=(c+1)*t+1)
    (rect : n+1=g*(c+1)) (hc : 2≤c) (hp : 0<h) (up : h≤g)
    (round : (h-1)*(c+2)<n+1 ∧ n+1≤h*(c+2)) :
    Possible t n D M ↔ limit g h c t k≤2*D := by
  have mp : 0<M := by rw [Nat.succ_mul] at space; omega
  have gp : 0<g := by omega
  constructor
  · rintro ⟨j,enc,b,works⟩
    by_cases size : 6*D<t*n
    · have ok := (AffineOptimal.exact _ _ _ _ j mp size).mp ⟨enc,b,works⟩
      exact Nat.le_trans (lower ht hk space rect hp up round j) ok.2
    have h1 := Nat.mul_le_mul_left g (show 3≤c+1 by omega)
    have h2 := Nat.mul_le_mul_left t (show (g-1)*3≤n by omega)
    rw [←Nat.mul_assoc] at h2
    unfold limit
    omega
  intro costOK
  unfold limit at costOK
  by_cases first : t*(g-1)≤2*D
  · have u := upper ht hk space rect gp (Nat.le_refl _) (by
      rw [rect]; exact Nat.mul_le_mul_left _ (by omega))
    exact ⟨g,_,_,Balanced.construct t n g D M ht mp gp (by simpa [u] using first)⟩
  have u := upper ht hk space rect hp up round.2
  exact ⟨h,_,_,Balanced.construct t n h D M ht mp hp (by omega)⟩

theorem byte (ht : 0<t) (hk : k≤t) (space : M+k=8*t+1) :
    Possible t 255 D M ↔ min (31*t) (28*t+24*k)≤2*D := by
  rw [frontier (c:=7) (g:=32) (h:=29) ht hk space (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  unfold limit
  omega

#print axioms lower
#print axioms upper
#print axioms frontier
#print axioms byte
end AffineRectangle
