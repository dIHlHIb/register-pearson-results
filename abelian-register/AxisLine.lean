import AxisRoute
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {f : G → Nat} {v w m n a b : Nat} {A B : G → Prop}

def MinDist (S : G → Prop) (n : Nat) (x : G) :=
  ∀ i, Ball S i x → n≤i

theorem Best.short (p : Best S f n x v) : MinDist S n x := by
  intro i h; obtain ⟨w,q⟩ := h.weigh f; exact (p i w q).1

theorem MinDist.left (p : MinDist S (n+m) (x+y)) (hy : Ball S m y) : MinDist S n x := by
  intro i e
  have := p _ (e.add hy)
  omega

theorem Ball.pure (r : Ball A n x) (unique : ∀ x, A x → x=g) : x=mul g n := by
  induction r with
  | zero => rfl
  | cons h _ ih => rw [unique _ h,ih,mul]

theorem evenLine (a : Centered S) (hg : S g) (p : MinDist S n (mul g n))
    (en : 12*u≤n) : Axis S g u := by
  have h (i : Nat) (hi : i≤12*u) : MinDist S i (mul g i) := by
    have c := Ball.shiftMem a hg ((n-i : Nat):Int)
    rw [shiftN,Int.natAbs_ofNat] at c
    apply MinDist.left _ c
    rw [←mul_add, Nat.add_sub_of_le (show i≤n by omega)]
    exact p
  refine ⟨hg,?_⟩
  intro z le j e
  cases z with
  | ofNat i =>
    change Ball S j (shift g i) at e
    rw [shiftN] at e
    exact h _ le _ e
  | negSucc i =>
    rw [Int.negSucc_eq,←Int.natCast_succ,shiftNeg,shiftN] at e
    have t := e.neg a
    rw [oppOpp] at t
    exact h _ le _ t

def Threshold (S : G → Prop) (f : G → Nat) (u : Nat) (x : G) (v b : Nat) :=
  ∃ n y w m z t, 4*u≤n ∧ Way (fun x => S x ∧ f x<b) f n y w ∧
    Way (fun x => S x ∧ b≤f x) f m z t ∧ n+m=20*u ∧ y+z=x ∧ w+t=v

theorem longAxis (a : Centered S) (small : card (Ball S (20*u))≤12*(u*u))
    (hu : 0<u) (p : Ball S (20*u) x) (short : MinDist S (20*u) x) :
    ∃ g, Axis S g u := by
  obtain ⟨f,ft,inj⟩ := labelList (Group.elems (G:=G))
  have all (x : G) := ft _ (complete x)
  obtain ⟨v,h,best⟩ := maxWay p short (fun x => Nat.le_of_lt (all x))
  have first : Threshold S f u x v (Group.elems (G:=G)).length :=
    ⟨_,_,_,0,0,0,by omega,h.sub (fun y hy => ⟨hy,all y⟩),.nil,rfl,rightZero _,rfl⟩
  obtain ⟨b,⟨n,y,w,m,z,t,ln,low,high,e,d,r⟩,mn⟩ :=
    RegisterLower.least (Threshold S f u x v) _ first
  have bpos : 0<b := by
    cases low with
    | nil => omega
    | cons g _ => have := g.2; omega
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  obtain ⟨i,y₁,w₁,j,z₁,t₁,l,h',e',d',r'⟩ := low.partition (fun y => f y<c)
  have sm : i<4*u := by
    by_cases u' : 4*u≤i
    · have := mn c ⟨_,_,_,_,_,_,u',l.sub (fun _ h => ⟨h.1.1,h.2⟩),
        (h'.sub (fun _ h => ⟨h.1.1,by have := h.2;omega⟩)).join
          (high.sub (fun _ h => ⟨h.1,by have := h.2; omega⟩)),by omega,by rw [←add_assoc,d',d],by omega⟩
      omega
    omega
  have highShort : m<4*u := by
    have hbest : Best S f (n+m) (y+z) (w+t) := by rw [e,d,r];exact best
    exact gridSmall small a (fun _ h => h) (fun _ h => h)
      low high e hbest ln
  have k : 12*u≤j := by omega
  have dist : MinDist S j z₁ := by
    have whole := best.short
    rw [←e,←d,←e',←d',Nat.add_comm i,add_comm y₁] at whole
    exact (whole.left ((high.sub (fun _ h => h.1)).ball)).left ((l.sub (fun _ h => h.1.1)).ball)
  have nz : ∃ g, S g ∧ f g=c := by
    cases h' with
    | nil => omega
    | @cons g _ _ _ t _ => exact ⟨g,t.1.1,by have := t.1.2;have := t.2; omega⟩
  obtain ⟨g,hg,eg⟩ := nz
  have az := h'.ball.pure (g:=g) (fun y h =>
    inj y (complete _) g (complete _) (by have := h.1.2; have := h.2;omega))
  rw [az] at dist
  exact ⟨_,evenLine a hg dist k⟩

#print axioms longAxis
end RegisterLimit
