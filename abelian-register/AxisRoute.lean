import AxisPath
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {f : G → Nat} {v w m n a b : Nat} {A B : G → Prop}

structure Route (S : G → Prop) (f : G → Nat) (n : Nat) (x : G) (v : Nat) where
  pt : Nat → G
  cost : Nat → Nat
  start : pt 0=0
  free : cost 0=0
  cut : ∀ i, i≤n → Way S f i (pt i) (cost i) ∧
    ∃ y w, Way S f (n-i) y w ∧ pt i+y=x ∧ cost i+w=v
  step : ∀ i, i<n → ∃ s, S s ∧ cost (i+1)=cost i+f s

theorem Way.route (p : Way S f n x v) : Nonempty (Route S f n x v) := by
  induction p with
  | nil =>
    refine ⟨⟨fun _ => 0, fun _ => 0,rfl,rfl,?_,by simp⟩⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨.nil,0,0,.nil,zero_add _,rfl⟩
  | @cons s y n v hs h ih =>
    obtain ⟨r⟩ := ih
    let pt : Nat → G := fun i => match i with
      | 0 => 0
      | k+1 => s+r.pt k
    let c : Nat → Nat := fun i => match i with
      | 0 => 0
      | k+1 => f s+r.cost k
    refine ⟨⟨pt,c,rfl,rfl,?_,?_⟩⟩
    · intro i hi
      cases i with
      | zero => exact ⟨.nil,_,_,.cons hs h,zero_add _,Nat.zero_add _⟩
      | succ i =>
        obtain ⟨u,z,t,d,e,k⟩ := r.cut i (by omega)
        rw [Nat.succ_sub_succ_eq_sub]
        exact ⟨.cons hs u,z,t,d,by dsimp [pt];rw [add_assoc,e],by dsimp [c];omega⟩
    intro i hi
    cases i with
    | zero => exact ⟨s,hs,by dsimp [c];rw [r.free];omega⟩
    | succ i =>
      obtain ⟨z,t,e⟩ := r.step i (by omega)
      exact ⟨z,t,by change f s + r.cost (i+1)=f s+r.cost i+f z;omega⟩

theorem Route.low {i : Nat} (r : Route A f n x v) (h : ∀ x, A x → f x<b)
    (ij : i<j) (jn : j≤n) : r.cost j + i*b < r.cost i + j*b := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t : r.cost j + i*b ≤ r.cost i+j*b := by
      by_cases e : i=j
      · rw [e]; exact Nat.le_refl _
      have := ih (by omega) (by omega);omega
    obtain ⟨s,hs,e⟩ := r.step j (by omega)
    have := h _ hs
    rw [Nat.succ_mul];omega

theorem Route.high {i : Nat} (r : Route A f n x v) (h : ∀ x, A x → b≤f x)
    (ij : i≤j) (jn : j≤n) : r.cost i+j*b ≤ r.cost j+i*b := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    obtain ⟨s,hs,e⟩ := r.step j (by omega)
    have := h _ hs
    have := ih (by omega)
    change r.cost j.succ = _ at e
    rw [Nat.succ_mul];omega

theorem Route.pair {i j : Nat} (r : Route A f n x v) (s : Route B f m y w)
    (ha : ∀ x, A x → S x) (hb : ∀ x, B x → S x)
    (best : Best S f (n+m) (x+y) (v+w)) (hi : i≤n) (hj : j≤m) :
    Way S f (i+j) (r.pt i+s.pt j) (r.cost i+s.cost j) ∧
    Best S f (i+j) (r.pt i+s.pt j) (r.cost i+s.cost j) := by
  obtain ⟨a,d,t,p,h,e⟩ := r.cut i hi
  obtain ⟨a',d',t',p',h',e'⟩ := s.cut j hj
  refine ⟨(a.sub ha).join (a'.sub hb),?_⟩
  apply Best.left _ ((p.sub ha).join (p'.sub hb))
  rw [shuffle,h,h',show i+j+(n-i+(m-j))=n+m by omega,
      show r.cost i + s.cost j + (t+t')=v+w by omega]
  exact best

#print axioms Route.pair
theorem gridSmall (small : card (Ball S (20*u))≤12*(u*u)) (a : Centered S)
    (ha : ∀ x, A x → S x ∧ f x<b) (hb : ∀ x, B x → S x ∧ b≤f x)
    (p : Way A f n x v) (q : Way B f m y w) (length : n+m=20*u)
    (best : Best S f (n+m) (x+y) (v+w)) (ln : 4*u≤n) : m<4*u := by
  obtain ⟨r⟩ := p.route
  obtain ⟨s⟩ := q.route
  have pair := fun {i j} (hi : i≤n) (hj : j≤m) =>
    r.pair s (fun x h => (ha x h).1) (fun x h => (hb x h).1) best hi hj
  have no (i j k l : Nat) (ij : i<j) (jn : j≤n) (km : k≤m) (lm : l≤m)
      (h : r.pt i+s.pt k=r.pt j+s.pt l) : False := by
    obtain ⟨p₁,p₂⟩ := pair (Nat.le_trans (Nat.le_of_lt ij) jn) km
    obtain ⟨q₁,q₂⟩ := pair jn lm
    rw [h] at p₁ p₂
    have t := p₂ _ _ q₁
    have t' := q₂ _ _ p₁
    have d := r.low (b:=b) (fun x h => (ha x h).2) ij jn
    have e := s.high (b:=b) (i:=l) (fun x h => (hb x h).2) (by omega) km
    have g := congrArg (fun x => x*b) (show i+k=j+l by omega)
    dsimp only at g
    rw [Nat.add_mul,Nat.add_mul] at g
    omega
  have z := packCount (Ball S (20*u)) (fun i j => r.pt i+s.pt j)
    (n:=m+1) (List.range (n+1)) List.nodup_range (by
      intro i hi j hj
      have := List.mem_range.mp hi
      exact Ball.mono a (by omega) (pair (i:=i) (j:=j) (by omega) (by omega)).1.ball) (by
        intro i hi j hj k l hk hl e
        dsimp only at e
        have i' := List.mem_range.mp hi
        have j' := List.mem_range.mp hj
        rcases Nat.lt_trichotomy i j with h|h|h
        · exact (no i j k l h (by omega) (by omega) (by omega) e).elim
        · subst j
          obtain ⟨p₁,p₂⟩ := pair (i:=i) (j:=k) (by omega) (by omega)
          obtain ⟨q₁,q₂⟩ := pair (i:=i) (j:=l) (by omega) (by omega)
          rw [e] at p₁ p₂
          have := (p₂ _ _ q₁).1
          have := (q₂ _ _ p₁).1
          exact ⟨rfl,by omega⟩
        exact (no j i l k h (by omega) (by omega) (by omega) e.symm).elim)
  rw [List.length_range] at z
  by_cases e : m<4*u
  · exact e
  have t := Nat.mul_le_mul (show 4*u+1≤n+1 by omega) (show 4*u≤m+1 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←Nat.mul_assoc u 4, Nat.mul_comm u 4, Nat.mul_assoc] at t
  have hh : 0 < (n+1)*(m+1) := Nat.mul_pos (by omega) (by omega)
  have zz := Nat.le_trans z small
  by_cases h : u=0
  · rw [h] at zz; simp only [Nat.mul_zero] at zz; omega
  omega

#print axioms gridSmall
end RegisterLimit
