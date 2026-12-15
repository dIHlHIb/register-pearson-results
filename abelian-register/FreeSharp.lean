import MixedSharp
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

namespace Twice
local instance doubled : Group (Bool × G) where
  add x y := (xor x.1 y.1,x.2+y.2)
  zero := (false,0)
  neg x := (x.1,-x.2)
  add_assoc := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    change (xor (xor a b) c,x+y+z)=(xor a (xor b c),x+(y+z))
    rw [add_assoc]
    cases a <;> cases b <;> cases c <;> rfl
  add_comm := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    change (xor a b,x+y)=(xor b a,y+x)
    rw [add_comm]
    cases a <;> cases b <;> rfl
  zero_add := by
    rintro ⟨a,x⟩
    change (xor false a,(0:G)+x)=(a,x)
    rw [zero_add]; cases a <;> rfl
  neg_add := by
    rintro ⟨a,x⟩
    change (xor a a,-x+x)=(false,0)
    rw [neg_add]; cases a <;> rfl
  elems := (elems (G:=G)).map (Prod.mk false) ++ (elems (G:=G)).map (Prod.mk true)
  nodup := by
    apply List.pairwise_append.mpr
    have aux (b : Bool) : ((elems (G:=G)).map (Prod.mk b)).Nodup := by
      apply List.pairwise_map.mpr
      exact (nodup (G:=G)).imp (fun {x y} h e => h (congrArg Prod.snd e))
    refine ⟨aux _,aux _,?_⟩
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp
  complete := by
    rintro ⟨b,x⟩
    cases b
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,complete _,rfl⟩))
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,complete _,rfl⟩))

theorem embed (x : G) (i : Nat) : mul (false,x) i=(false,mul x i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [mulRight,ih,mulRight]; rfl

theorem large (w : Weights d p L)
    (h : ∀ x∈p, x≠d) : 2*p.length≤L := by
  induction w with
  | nil => simp
  | @cons k n p x pos g _ ih =>
    have ne : k≠1 := fun e => h x (by simp) (by rw [g,e]; exact rightZero _)
    have := ih (fun y hy => h _ (by simp [hy]))
    rw [List.length_cons]
    omega

variable {N : Nat} [NeZero N]
local instance circle (M : Nat) [NeZero M] : Group (Fin M) := RegisterBridge.cyclicGroup M
open Circle

theorem sharpFree (h : 2≤N) :
    ∃ p : List (Bool × Fin N), p.length=N ∧ valid p ∧ card (sums p)=2*N ∧
      (∀ d L, Weights d p L → ¬Free d L) ∧ ∀ x, sums p x := by
  let x : Bool × Fin N := (true,0)
  let y : Bool × Fin N := (false,step N)
  let p := x::List.replicate (N-1) y
  have len : p.length=N := by simp [p]; omega
  have f : Free y (N-1) := by
    intro i a b g
    unfold y at g
    rw [embed] at g
    exact circleFree (N:=N) (by omega) i a b (congrArg Prod.snd g)
  have fx : Free x 1 := by
    intro i a b
    rw [show i=1 by omega,show mul x 1=x from rightZero _]
    intro g; exact Bool.noConfusion (congrArg Prod.fst g)
  have ok : valid p := by
    refine ⟨fx,validCopies f,?_⟩
    rw [copies]
    rintro _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩ g
    cases i with
    | zero =>
      rw [show mul x 0=0 from rfl,zero_add] at g
      exact ⟨rfl,g⟩
    | succ i =>
      rw [show i=0 by omega,show mul x 1=x from rightZero _] at g
      unfold y at g
      rw [embed] at g
      exact Bool.noConfusion (congrArg Prod.fst g)
  have size : (elems (G:=Bool × Fin N)).length=2*N := by
    change (((elems (G:=Fin N)).map (Prod.mk false))++
      ((elems (G:=Fin N)).map (Prod.mk true))).length=_
    rw [List.length_append,List.length_map,List.length_map,show (elems (G:=Fin N)).length=N from
      RegisterBridge.order N]
    omega
  have no (d : Bool × Fin N) (L) (w : Weights d p L) (g : Free d L) : False := by
    have m := w.size
    have t := bound (ray d L)
    rw [raySize g] at t
    have a := large w (by
      intro z hz e
      subst z
      rcases List.mem_cons.mp hz with hx|hy
      · subst d
        apply g 2 (by omega) (by omega)
        rw [mulRight,show mul x 1=x from rightZero _]
        change (false,(0:Fin N)+0)=(false,0)
        rw [zero_add]
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
      apply g N (by omega) (by omega)
      unfold y; rw [embed]; congr 1
      apply Fin.ext
      rw [value,Nat.mod_self,Fin.val_zero])
    omega
  have low : 2*N≤card (sums p) := by
    apply Nat.le_of_not_gt; intro sm
    obtain ⟨d,L,w,g,_⟩ := lev ok (by omega)
    exact no _ _ w g
  refine ⟨p,len,ok,by have := bound (sums p); omega,no,?_⟩
  intro z
  exact exhaust (A:=sums p) (B:=fun _ => True) (fun _ _ => trivial)
    (Nat.le_trans (bound _) (by omega)) z trivial

#print axioms sharpFree
end Twice

end Mixed
end WordSum
