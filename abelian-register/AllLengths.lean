import LoneSharp
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- The first possible size at which an interval lift can fail. The list
ns gives the lengths of long words. The u free letters include both
letters from each length-two word. -/
def threshold (ns : List Nat) (u : Nat) :=
  if ns.length=0 then 2*u else ns.sum+2*ns.length+2*u-1

theorem below (h : Good p l)
    (sm : card (joint p l)<threshold (l.map Row.n) p.length) : Lift p l := by
  unfold threshold at sm
  rw [List.length_map] at sm
  split at sm
  · rename_i e
    have t := List.length_eq_zero_iff.mp e
    subst l
    rw [zeroRow] at sm
    exact freeLift (lev h.1 sm)
  apply inverse h
  unfold price cost mass
  omega

theorem ambient (h : Good p l)
    (sm : (elems (G:=G)).length<threshold (l.map Row.n) p.length) :
    ∃ d n m, Weights d p n ∧ Letters d l m ∧ Free d (m+n) ∧
      joint p l=ray d (m+n) ∧ ∀ x, singleSpan d x := by
  obtain ⟨d,n,m,v,w,f,e⟩ := below h (Nat.lt_of_le_of_lt (bound _) sm)
  refine ⟨d,n,m,v,w,f,e,?_⟩
  intro x
  apply Classical.byContradiction
  intro no
  have inside (y) (g : joint p l y) : singleSpan d y := by
    rw [e] at g
    obtain ⟨i,_,rfl⟩ := g
    exact mulSpan _ _
  let T (y : G) := joint p l (x+y)
  have t : card T=card (joint p l) := translateCard _ _
  have z : card (fun y => joint p l y ∧ T y)≤0 := shortCover _ [] (by
    rintro y ⟨a,b⟩
    exact (no (((spanSub _).move (inside _ a)).mp (inside _ b))).elim)
  have q := inclExcl (joint p l) T
  have b := bound (fun y => joint p l y ∨ T y)
  have c := ceiling p l
  have := h.floor
  unfold threshold at sm
  rw [List.length_map] at sm
  unfold price cost mass at c
  unfold mass at *
  split at sm <;> omega

def Fails (ns : List Nat) (u : Nat) :=
  ∃ (G : Type) (_ : Group G) (p : List G) (l : List (Row G)),
    l.map Row.n=ns ∧ p.length=u ∧ Good p l ∧
    (∀ d n m, Weights d p n → Letters d l m → ¬Free d (m+n)) ∧
    card (joint p l)=threshold ns u ∧ (elems (G:=G)).length=threshold ns u

theorem noFree (h : safe l) : Good [] l := ⟨trivial,h,(nilApart _).symm⟩
theorem jointNil (l : List (Row G)) : joint [] l=reach l := by
  rw [joint,plusSwap]; exact nilLeft _

attribute [local instance] Twice.doubled
local instance circle (M : Nat) [NeZero M] : Group (Fin M) := RegisterBridge.cyclicGroup M

/-- Exactness for each shape with at least two letters, in a group of
order equal to the threshold. Even dropping interval coverage fails. -/
theorem exactness (ns : List Nat) (u : Nat)
    (long : ∀ n∈ns, 3≤n) (size : 2≤ns.sum+u) : Fails ns u := by
  by_cases b : ns.length=0
  · have t := List.length_eq_zero_iff.mp b
    subst ns
    simp at size
    letI : NeZero u := ⟨by omega⟩
    obtain ⟨p,j,v,c,w,_⟩ := Twice.sharpFree size
    refine ⟨Bool × Fin u,inferInstance,p,[],rfl,j,⟨v,trivial,nilApart _⟩,?_,?_,?_⟩
    · intro d n m z h; cases h; rw [Nat.zero_add]; exact w d n z
    · rw [zeroRow]; exact c
    change (((elems (G:=Fin u)).map (Prod.mk false))++
      ((elems (G:=Fin u)).map (Prod.mk true))).length=2*u
    rw [List.length_append,List.length_map,List.length_map,show (elems (G:=Fin u)).length=u from
      RegisterBridge.order u]; omega
  let N := threshold ns u
  have e : ns.sum+2*ns.length+2*u=N+1 := by unfold N threshold; rw [if_neg b]; omega
  letI : NeZero N := ⟨by omega⟩
  by_cases z : u=0
  · subst u
    by_cases t : 2≤ns.length
    · obtain ⟨l,v,_,h,w,c,_⟩ := Circle.sharp (N:=N) ns t long (by omega)
      refine ⟨Fin N,inferInstance,[],l,v,rfl,noFree h,?_,?_,RegisterBridge.order _⟩
      · intro d n m q k; cases q; rw [Nat.add_zero]; exact w d m k
      rwa [jointNil]
    obtain ⟨r,h,a⟩ : ∃ r, 3≤r ∧ ns=[r] := by
      cases ns with
      | nil => simp at b
      | cons x l =>
        rw [List.length_cons] at t
        have := long x (by simp)
        rw [show l=[] from List.length_eq_zero_iff.mp (by omega)]
        exact ⟨x,this,rfl⟩
    have q : r+1=N := by rw [a] at e; simp at e; omega
    obtain ⟨x,d,h,w,y⟩ := Lone.sharp q h
    refine ⟨Fin N,inferInstance,[],[x],by rw [a]; simp [d],rfl,noFree h,?_,?_,RegisterBridge.order _⟩
    · intro d n m q s
      cases q
      cases s with
      | cons k z => cases z; exact y d _ k
    rw [jointNil,one]; exact w
  obtain ⟨l,d,_,h,w,c,_⟩ := sharp (N:=N) (u:=u) ns (by omega) (by omega) long e
  exact ⟨Fin N,inferInstance,List.replicate u (mul (Circle.step N) 2),l,d,
    List.length_replicate,h,w,c,RegisterBridge.order _⟩

#print axioms below
#print axioms ambient
#print axioms exactness

end Mixed
end WordSum
