import BoundaryBlocks
import BoundarySharp
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}
namespace Single
variable {P H T : G → Prop}

/-- In a short arc, a coset progression containing the first two and
last points has no gap. -/
theorem arc (f : Free e (2*L)) (pos : 1≤L)
    (sub : ∀ y, A y → ray e L y) (az : A 0) (unitE : A e) (last : A (mul e L))
    (b : Blocks A) : A=ray e L := by
  have empty (v) (h : period A v) : v=0 := by
    have av : A v := by simpa only [zero_add] using (h 0).mp az
    obtain ⟨i,hi,rfl⟩ := sub _ av
    obtain ⟨j,hj,t⟩ := sub _ ((h _).mp last)
    rw [←mul_add] at t
    have := f.inj (by omega) (by omega) t
    rw [show i=0 by omega]; rfl
  obtain ⟨d,k,h⟩ := b
  have eq : A=ray d k := by
    apply funext
    intro y; apply propext
    refine ⟨?_,fun g => h.symm ▸ subRight (perSub A).zero _ _ g⟩
    intro a
    obtain ⟨u,v,p,q,r⟩ := (show plus (period A) (ray d k) y from h ▸ a)
    rw [empty _ p,zero_add] at r
    rwa [←r]
  rw [eq] at unitE last sub
  obtain ⟨i,hi,w⟩ := unitE
  have ne := unit f (by omega)
  have p : 0<i := Nat.pos_of_ne_zero (fun g => ne (by rw [w,g]; rfl))
  obtain ⟨j,hj,t⟩ := sub d ⟨1,by omega,(rightZero _).symm⟩
  have run (n) (le : n≤k) : n*j≤L ∧ mul d n=mul e (n*j) := by
    induction n with
    | zero => rw [Nat.zero_mul]; exact ⟨by omega,rfl⟩
    | succ n ih =>
      obtain ⟨u,z⟩ := ih (by omega)
      have r : mul d (n+1)=mul e ((n+1)*j) := by
        rw [mulRight,z,Nat.succ_mul,mul_add,t]
      obtain ⟨v,hv,a⟩ := sub _ ⟨n+1,le,rfl⟩
      rw [r] at a
      have := f.inj (i:=(n+1)*j) (by rw [Nat.succ_mul]; omega) (by omega) a
      exact ⟨by omega,r⟩
  have z := run i hi
  have r : mul e 1=mul e (i*j) := (rightZero _).trans (w.trans z.2)
  have a := f.inj (by omega) (by omega) r
  have j1 : j=1 := by
    have h := Nat.mul_le_mul_right j p
    rw [Nat.one_mul] at h
    by_cases b : j=0
    · rw [b,Nat.mul_zero] at a; omega
    omega
  rw [j1,show mul e 1=e from rightZero _] at t
  subst d
  obtain ⟨v,hv,u⟩ := last
  have k1 := (run k (by omega)).1
  rw [j1,Nat.mul_one] at k1
  have := f.inj (by omega) (by omega) u
  rwa [show L=k by omega]

theorem sharpBlocksLong (e : G) (ns : List Nat) (u : Nat) (pos : 1≤ns.length)
    (long : ∀ n ∈ ns, 3≤n) (size : ns.sum+2*ns.length+2*u=L) (f : Free e (2*L)) :
    let p := List.replicate u (mul e 2)
    ∃ l : List (Row G), l.map Row.n=ns ∧ Good p l ∧
      card (joint p l)=L ∧ ¬Blocks (joint p l) := by
  intro p
  have b : Free e L := fun i h t => f i h (by omega)
  obtain ⟨l,s,g,eq,_,_,cnt⟩ := sharpAperiodic e ns u pos long size b
  have n := congrArg List.length s
  rw [List.length_map] at n
  have r := massFloor l
  unfold mass at r; rw [s] at r
  refine ⟨l,s,g,cnt,?_⟩
  rw [eq]
  intro h
  have t := arc f (by omega) (A:=notch e L)
    (by rintro _ ⟨i,q,_,rfl⟩; exact ⟨i,q,rfl⟩)
    ⟨0,by omega,by omega,rfl⟩ ⟨1,by omega,by omega,(rightZero _).symm⟩
    ⟨L,by omega,by omega,rfl⟩ h
  exact notchGap b (by omega) (by rw [t]; exact ⟨_,by omega,rfl⟩)

#print axioms sharpBlocksLong


theorem sharpBlocksFree (e : G) (u : Nat) (pos : 2≤u) (f : Free e (2*(2*u))) :
    ∃ p : List G, p.length=u ∧ Good p [] ∧ card (joint p [])=2*u ∧ ¬Blocks (joint p []) := by
  let x := mul e (u+1)
  let p := x::List.replicate (u-1) e
  have len : p.length=u := by unfold p; rw [List.length_cons,List.length_replicate]; omega
  have b : Free e (2*u) := fun i h t => f i h (by omega)
  have ex : x≠0 := b _ (by omega) (by omega)
  have ok : Good p [] := by
    refine ⟨⟨?_,validCopies (fun i h t => b _ h (by omega)),?_⟩,trivial,nilApart _⟩
    · intro i h t; rw [show i=1 by omega,show mul x 1=x from rightZero _]; exact ex
    rw [copies]
    rintro y _ h ⟨i,t,rfl⟩ q
    rcases eitherStep h with rfl|rfl
    · exact ⟨rfl,by rwa [zero_add] at q⟩
    unfold x at q
    rw [←mul_add] at q
    exact (b _ (by omega) (by omega) q).elim
  have eq : joint p []=plus (ray x 1) (ray e (u-1)) := by
    unfold p; rw [zeroRow,sums,copies]
  have sub (v) (h : joint p [] v) : ray e (2*u) v ∧ v≠mul e u := by
    rw [eq] at h
    obtain ⟨y,_,q,⟨i,t,rfl⟩,rfl⟩ := h
    rcases eitherStep q with rfl|rfl
    · rw [zero_add]
      exact ⟨⟨i,by omega,rfl⟩,fun r => by have := b.inj (by omega) (by omega) r; omega⟩
    unfold x; rw [←mul_add]
    exact ⟨⟨_,by omega,rfl⟩,fun r => by have := b.inj (by omega) (by omega) r; omega⟩
  have ub := fun y h => (sub y h).1
  have gap : ¬joint p [] (mul e u) := fun h => (sub _ h).2 rfl
  have bad : ¬Blocks (joint p []) := by
    intro h
    have full := arc f (by omega) ub (first _ _) (by
      rw [eq]; exact subRight (origin _ _) _ _ ⟨1,by omega,(rightZero _).symm⟩)
      (by
        rw [eq]
        exact ⟨_,_,single x,⟨u-1,by omega,rfl⟩,by
          unfold x; rw [←mul_add,show u+1+(u-1)=2*u by omega]⟩) h
    exact gap (by rw [full]; exact ⟨_,by omega,rfl⟩)
  have hi := inc ub gap ⟨u,by omega,rfl⟩
  rw [raySize b] at hi
  have lo : ¬card (joint p [])<price p [] := fun h => bad (blocks ok h)
  rw [price,costNil,len] at lo
  exact ⟨p,len,ok,by omega,bad⟩

/-- For every length list with at least two letters, the uniform
coset-progression theorem is sharp in any group with ord(e)>2C. -/
theorem sharpBlocks (e : G) (ns : List Nat) (u : Nat) (total : 2≤ns.sum+u)
    (long : ∀ n ∈ ns, 3≤n) (size : ns.sum+2*ns.length+2*u=L) (f : Free e (2*L)) :
    ∃ (p : List G) (l : List (Row G)), p.length=u ∧ l.map Row.n=ns ∧
      Good p l ∧ card (joint p l)=L ∧ ¬Blocks (joint p l) := by
  by_cases h : 1≤ns.length
  · obtain ⟨l,z,g,c,t⟩ := sharpBlocksLong e ns u h long size f
    exact ⟨_,_,List.length_replicate,z,g,c,t⟩
  have z := List.length_eq_zero_iff.mp (show ns.length=0 by omega)
  subst ns
  simp at size total
  subst L
  obtain ⟨p,r,g,c,t⟩ := sharpBlocksFree e u total f
  exact ⟨_,[],r,rfl,g,c,t⟩

#print axioms sharpBlocks

end Single
end Mixed
end WordSum
